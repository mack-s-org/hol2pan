#!/usr/bin/env python3
"""The hol2pan Iron-Law Gate (Zero-GC 16 KB Slot + Exact Term.aconv + WCET + Pinned Spec SHA-256).

Enforces:
  1. SHA-256 pinned specs (`SPEC_HASHES.sha256`, before and after Holmake).
  2. Raw-byte SML / Holmakefile anti-cheat sandbox (bans cheat/admit/mk_thm/new_axiom/
     adjoin_to_theory/HolSmtLib/TextIO/OS/CommandLine/C files, with antiquote-aware
     SML comment stripping and strict Holmakefile allowlist).
  3. Zero C/C++ source files anywhere in `src/`, `targets/`, or the audited example.
  4. Generated `*Theory.sml` exact schema verification (blocks fake `.uo`/`.sml` injection).
  5. Kernel-level `scripts/hol_audit.sml` audit (exact `Term.aconv` on whole-binary
     correctness + `∃ms0` non-vacuity + mandatory exact WCET tick numeral `K >= 1`,
     0 hypotheses, DISK_THM-only oracles, ONLY 4 foundational `bool` axioms across
     all transitive ancestors, `code_bytes <= 16,384`).
  6. Pure-Python ELF64 verifier (`scripts/elf64_check.py`): static non-PIE `ET_EXEC`,
     zero `PT_INTERP`/`libc`, `gap_bytes=0`, zero rogue `svc #0` in Pancake code
     (and zero total `svc #0` in bare-metal), byte-for-byte match against HOL4 bytes.
  7. Optional theorem catalog verification when `theorem_catalog` is set in the manifest.
"""
from __future__ import annotations

import hashlib
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import elf64_check  # noqa: E402

REQUIRED = (
    "target_mode",
    "holmake_dir",
    "runtime_holmake_dir",
    "binary",
    "hash_file",
    "spec_hashes",
    "audit_theory",
    "audit_theorem",
    "nonvacuous_theorem",
    "spec_theory",
    "spec_run_const",
    "spec_step_const",
    "prog_theory",
    "wcet_theorem",
    "contract_theory",
    "compile_theory",
    "code_prefix",
    "shim_theory",
)

HEX64 = re.compile(r"\A[0-9a-f]{64}\Z")
CHEAT_RE = re.compile(r"\b(cheat|cheat_tac|admit)\b", re.IGNORECASE)
FORBIDDEN_RAW_RE = re.compile(
    r"\b(mk_thm|new_axiom|mk_axiom_thm|disk_thm|add_tag|mk_oracle_thm|"
    r"new_theory_tag|mk_thm_with_tag|"
    r"adjoin_to_theory|overload_on|clear_overloads_on|temp_overload_on|"
    r"parse_from_grammars|add_rule|temp_add_rule|set_mapped_fixity|"
    r"set_fixity|add_infix|add_persistent_funs|del_consts|add_funs|"
    r"use|PolyML|BinIO|Posix|Unix|Systeml|"
    r"TheoryReader|RawTheoryReader|HOLFileSys|"
    r"Portable|Foreign|RunCall|Bootstrap|FileSys|TextPrimIO|BinPrimIO|"
    r"ImperativeIO|StreamIO|PrimIO|Unsafe|Thread|Signal|"
    r"Socket|INetSock|UnixSock|GenericSock|SML90|Meta|Holmake_tools|"
    r"HOL_Interactive|holpathdb|loadPath|"
    r"HolSmtLib|satTools|EmitML|EmitTeX|add_thms|del_funs|add_conv|extend_compset|the_compset|"
    r"Process|system|atExit|openOut|openAppend|openIn)\b|"
    r"\bcomputeLib\.(del_consts|add_funs|add_thms|del_funs)\b"
)
FORBIDDEN_CODE_RE = re.compile(r"\b(TextIO|CommandLine|OS)\b")
HARDCODED_DEV_PATH_RE = re.compile(r"(/Users/|/home/|C:\\Users\\)")
SOURCE_SUFFIXES = (".sml", ".sig", ".ML")
BANNED_C_SUFFIXES = (".c", ".h", ".cc", ".cpp", ".cxx", ".hpp")
ALLOWED_HOL_DIR_SUFFIXES = (".sml", ".sig", ".ML", ".S")
HOLMAKEFILE_VAR_RE = re.compile(
    r"\A(INCLUDES|HOLHEAP|OPTIONS|EXTRA_CLEANS)\s*(\?=|=)\s*(.*)\Z"
)
HOLMAKEFILE_UNSAFE_RE = re.compile(r"(:|`|;|\||>|<|\$\{|\$\(\s*(?:shell|eval|call)\b)")
HOLMAKEFILE_OPT_RE = re.compile(r"\A[A-Za-z0-9_]+\Z")
THEORY_SML_RE = re.compile(
    r'\Astructure (?P<t>[A-Za-z0-9_]+)Theory :> (?P=t)Theory = struct '
    r'val _ = if !Globals\.print_thy_loads then TextIO\.print "Loading (?P=t)Theory \.\.\. " else \(\) '
    r'open Type Term Thm '
    r'(?:local open [A-Za-z0-9_ ]+ in end; )?'
    r'structure TDB = struct '
    r'val path = OS\.Path\.base \(#\(FILE\)\) \^ "\.dat" '
    r'val timestamp = HOLFileSys\.modTime path '
    r'val thydata = TheoryReader\.load_thydata \{ thyname = "(?P=t)", hash = "[0-9a-f]+", path = path \} '
    r'fun find s = #1 \(valOf \(Symtab\.lookup thydata s\)\) '
    r'end '
    r'val \(\) = Theory\.record_metadata "(?P=t)" \{timestamp=TDB\.timestamp, path=TDB\.path\} '
    r'(?:fun op [A-Za-z0-9_\']+ _ = \(\) val op [A-Za-z0-9_\']+ = TDB\.find "[A-Za-z0-9_\']+" )*'
    r'val _ = if !Globals\.print_thy_loads then TextIO\.print "done\\n" else \(\) '
    r'val _ = Theory\.load_complete "(?P=t)" '
    r'end\Z'
)

# Pinned assembly-export library allowed to write .S via TextIO.openOut (never allowed cheats/axioms)
EXPORT_LIB_NAMES = ("panCompileArm8Lib.sml",)


def _scan_sml_string(text: str, i: int, out: list[str]) -> int:
    n = len(text)
    ws = " \t\n\r\f\v"
    out.append('"')
    i += 1
    while i < n:
        ch = text[i]
        out.append(ch)
        i += 1
        if ch == "\\":
            if i >= n:
                return -1
            if text[i] in ws:
                while i < n and text[i] in ws:
                    out.append(text[i])
                    i += 1
                if i < n and text[i] == "\\":
                    out.append("\\")
                    i += 1
                else:
                    return -1
            else:
                out.append(text[i])
                i += 1
        elif ch == '"':
            return i
    return -1


def _scan_antiquote_parens(text: str, i: int, out: list[str]) -> int:
    n = len(text)
    out.append("^(")
    i += 2
    pdepth = 1
    cdepth = 0
    while i < n and pdepth > 0:
        if cdepth == 0 and text[i] == '"':
            ni = _scan_sml_string(text, i, out)
            if ni < 0:
                return -1
            i = ni
        elif cdepth == 0 and text[i : i + 2] == "``":
            out.append("``")
            i += 2
            closed = False
            while i < n:
                if text[i : i + 2] == "^(":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return -1
                    i = ni
                elif text[i] == "\\" and i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                elif text[i : i + 2] == "``":
                    out.append("``")
                    i += 2
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return -1
        elif cdepth == 0 and text[i] == "`":
            out.append("`")
            i += 1
            closed = False
            while i < n:
                if text[i : i + 2] == "^(":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return -1
                    i = ni
                elif text[i] == "\\" and i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                elif text[i] == "`":
                    out.append("`")
                    i += 1
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return -1
        elif cdepth == 0 and text[i] in ("“", "‘", "«"):
            close_ch = {"“": "”", "‘": "’", "«": "»"}[text[i]]
            out.append(text[i])
            i += 1
            closed = False
            while i < n:
                if text[i : i + 2] == "^(" and close_ch != "»":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return -1
                    i = ni
                elif text[i] == close_ch:
                    out.append(close_ch)
                    i += 1
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return -1
        elif text[i : i + 2] == "(*":
            cdepth += 1
            i += 2
        elif cdepth > 0 and text[i : i + 2] == "*)":
            cdepth -= 1
            i += 2
        elif cdepth > 0:
            i += 1
        elif text[i] == "(":
            pdepth += 1
            out.append("(")
            i += 1
        elif text[i] == ")":
            pdepth -= 1
            out.append(")")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return i if (pdepth == 0 and cdepth == 0) else -1


def strip_sml_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i] == '"':
            ni = _scan_sml_string(text, i, out)
            if ni < 0:
                return text
            i = ni
        elif depth == 0 and text[i : i + 2] == "``":
            out.append("``")
            i += 2
            closed = False
            while i < n:
                if text[i : i + 2] == "^(":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return text
                    i = ni
                elif text[i] == "\\" and i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                elif text[i : i + 2] == "``":
                    out.append("``")
                    i += 2
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return text
        elif depth == 0 and text[i] == "`":
            out.append("`")
            i += 1
            closed = False
            while i < n:
                if text[i : i + 2] == "^(":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return text
                    i = ni
                elif text[i] == "\\" and i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                elif text[i] == "`":
                    out.append("`")
                    i += 1
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return text
        elif depth == 0 and text[i] in ("“", "‘", "«"):
            close_ch = {"“": "”", "‘": "’", "«": "»"}[text[i]]
            out.append(text[i])
            i += 1
            closed = False
            while i < n:
                if text[i : i + 2] == "^(" and close_ch != "»":
                    ni = _scan_antiquote_parens(text, i, out)
                    if ni < 0:
                        return text
                    i = ni
                elif text[i] == close_ch:
                    out.append(close_ch)
                    i += 1
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                return text
        elif text[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "*)":
            depth -= 1
            if depth == 0:
                out.append(" ")
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    if depth != 0:
        return text
    return "".join(out)


def validate_holmakefile(f: Path, root: Path, hol_dir_set: set[Path]) -> str | None:
    rel = f.relative_to(root)
    txt = f.read_text(errors="replace")
    if HARDCODED_DEV_PATH_RE.search(txt):
        return f"HARDCODED_DEV_PATH ({rel})"
    if CHEAT_RE.search(txt):
        return f"CHEAT_FOUND ({rel})"
    m = FORBIDDEN_RAW_RE.search(txt)
    if m:
        return f"FORBIDDEN_PRIMITIVE ({m.group(0)} in {rel})"
    raw_lines = txt.splitlines()
    for lineno, raw in enumerate(raw_lines, 1):
        if raw.startswith("\t"):
            return f"UNSAFE_HOLMAKEFILE ({rel}: line {lineno} tab recipe)"
    logical: list[tuple[int, str]] = []
    buf = ""
    start_line = 1
    for lineno, raw in enumerate(raw_lines, 1):
        s = raw.strip()
        if not buf:
            if not s or s.startswith("#"):
                continue
            start_line = lineno
        if s.endswith("\\"):
            buf += " " + s[:-1].strip()
        else:
            buf = (buf + " " + s).strip() if buf else s
            logical.append((start_line, buf))
            buf = ""
    if buf:
        logical.append((start_line, buf))
    for lineno, line in logical:
        if HOLMAKEFILE_UNSAFE_RE.search(line) or line.lower().startswith("include "):
            return f"UNSAFE_HOLMAKEFILE ({rel}: line {lineno})"
        vm = HOLMAKEFILE_VAR_RE.match(line)
        if not vm:
            return f"UNSAFE_HOLMAKEFILE ({rel}: line {lineno})"
        var_name = vm.group(1)
        rhs = vm.group(3).strip()
        if var_name == "HOLHEAP":
            if not rhs.startswith("$(CAKEMLDIR)/") or ".." in Path(rhs).parts:
                return f"UNSAFE_HOLHEAP ({rel}: line {lineno})"
        elif var_name == "INCLUDES":
            for tok in rhs.split():
                if tok.startswith("$(CAKEMLDIR)/") or tok.startswith("$(HOLDIR)/"):
                    sub = tok.split(")/", 1)[1]
                    if not sub or ".." in Path(sub).parts or "$" in sub:
                        return f"UNSAFE_HOLMAKEFILE_INCLUDE ({rel}: {tok})"
                else:
                    if tok.startswith("/") or "$" in tok:
                        return f"UNSAFE_HOLMAKEFILE_INCLUDE ({rel}: {tok})"
                    cand = (f.parent / tok).resolve()
                    if (root not in cand.parents and cand != root) or cand not in hol_dir_set:
                        return f"UNSAFE_HOLMAKEFILE_INCLUDE ({rel}: {tok})"
        elif var_name == "OPTIONS":
            for tok in rhs.split():
                if not HOLMAKEFILE_OPT_RE.match(tok):
                    return f"UNSAFE_HOLMAKEFILE ({rel}: line {lineno} option {tok})"
        elif var_name == "EXTRA_CLEANS":
            for tok in rhs.split():
                if "/" in tok or "\\" in tok or ".." in tok or "$" in tok:
                    return f"UNSAFE_HOLMAKEFILE ({rel}: line {lineno} extra_clean {tok})"
    return None


def verify_generated_theories(root: Path, hol_dirs: list[Path]) -> str | None:
    seen: set[Path] = set()
    for d in hol_dirs:
        candidates = list(d.rglob("*Theory.sml"))
        objs = d / ".hol" / "objs"
        if objs.is_dir():
            for uo in sorted(objs.glob("*.uo")):
                stem = uo.stem
                if stem.endswith("Theory"):
                    src = d / f"{stem[:-6]}Script.sml"
                    thy_sml = objs / f"{stem}.sml"
                    thy_dat = objs / f"{stem}.dat"
                    if not src.is_file() or not thy_sml.is_file() or not thy_dat.is_file():
                        rel = uo.relative_to(root) if root in uo.parents else uo
                        return f"UNEXPECTED_GENERATED_OBJ ({rel})"
                    if thy_dat.stat().st_mtime + 1e-6 < src.stat().st_mtime:
                        rel = thy_dat.relative_to(root) if root in thy_dat.parents else thy_dat
                        return f"STALE_THEORY_DAT ({rel})"
                else:
                    src = d / f"{stem}.sml"
                    if not src.is_file():
                        rel = uo.relative_to(root) if root in uo.parents else uo
                        return f"UNEXPECTED_GENERATED_OBJ ({rel})"
        for f in sorted(candidates):
            if not f.is_file() or f in seen:
                continue
            seen.add(f)
            norm = " ".join(f.read_text(errors="replace").split())
            if not THEORY_SML_RE.match(norm):
                rel = f.relative_to(root) if root in f.parents else f
                return f"FORBIDDEN_GENERATED_THEORY ({rel})"
    return None


def fail(reason: str) -> int:
    print(f"end_to_end=false reason={reason}")
    return 1


def read_manifest(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for n, line in enumerate(path.read_text().splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if "=" not in line:
            raise ValueError(f"line {n}: no '='")
        k, v = line.split("=", 1)
        k, v = k.strip(), v.strip()
        if k in out:
            raise ValueError(f"line {n}: duplicate key {k}")
        out[k] = v
    missing = [k for k in REQUIRED if not out.get(k)]
    if missing:
        raise ValueError("missing keys: " + ",".join(missing))
    return out


def inside(root: Path, rel: str) -> Path:
    p = (root / rel).resolve()
    if root not in p.parents and p != root:
        raise ValueError(f"path leaves repository: {rel}")
    return p


def verify_pinned_specs(
    root: Path,
    spec_hashes_path: Path,
    m: dict[str, str],
    hol_dir: Path,
    rt_hol_dir: Path,
    spec_dir: Path,
) -> str | None:
    if not spec_hashes_path.is_file():
        return f"SPEC_HASH_FILE_MISSING ({spec_hashes_path.name})"
    entries: list[tuple[str, Path, str]] = []
    seen: set[Path] = set()
    for n, raw in enumerate(spec_hashes_path.read_text().splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return f"SPEC_HASH_FILE_MALFORMED (line {n})"
        digest, rel = parts[0].strip(), parts[1].strip()
        if not HEX64.match(digest):
            return f"SPEC_HASH_FILE_MALFORMED (line {n}: invalid sha256)"
        try:
            target = inside(root, rel)
        except ValueError as e:
            return f"SPEC_HASH_FILE_MALFORMED ({e})"
        if target in seen:
            return f"SPEC_HASH_FILE_MALFORMED (duplicate path {rel})"
        seen.add(target)
        entries.append((digest, target, rel))
    rt_linux = (root / "targets" / "linux_arm64" / "hol4").resolve()
    required_targets = [
        (spec_dir / f"{m['spec_theory']}Script.sml").resolve(),
        (rt_hol_dir / f"{m['contract_theory']}Script.sml").resolve(),
        (rt_linux / "panFrameSpecScript.sml").resolve(),
        (rt_linux / "panFrameRunnerScript.sml").resolve(),
        (rt_linux / "panFrame16RunnerScript.sml").resolve(),
        (rt_linux / "panFrame64RunnerScript.sml").resolve(),
        (rt_linux / "panCompileCvScript.sml").resolve(),
        (rt_linux / "panCompileLiftScript.sml").resolve(),
        (rt_linux / "panCompileArm8Lib.sml").resolve(),
        (root / "src" / "hol2panCoreScript.sml").resolve(),
        (root / "src" / "hol2panLoopScript.sml").resolve(),
    ]
    if m["target_mode"].startswith("baremetal"):
        required_targets.append((rt_linux / "panShimSpecScript.sml").resolve())
    if m.get("compiler_dir"):
        comp_dir = inside(root, m["compiler_dir"])
        required_targets.extend(
            [
                (comp_dir / "hol2panV2CoreScript.sml").resolve(),
                (comp_dir / "hol2panArenaScript.sml").resolve(),
            ]
        )
    if len(entries) < len(required_targets):
        return f"SPEC_HASH_FILE_MALFORMED (expected >= {len(required_targets)} pinned spec files, got {len(entries)})"
    for req in required_targets:
        if req not in seen:
            rel_req = req.relative_to(root) if root in req.parents else req
            return f"SPEC_HASH_MISSING_REQUIRED ({rel_req})"
    for want, target, rel in entries:
        if not target.is_file():
            return f"SPEC_FILE_MISSING ({rel})"
        got = hashlib.sha256(target.read_bytes()).hexdigest()
        if got != want:
            return f"SPEC_HASH_MISMATCH ({rel}: got {got} != pinned {want})"
    return None


def scan_forbidden_sources(root: Path, hol_dirs: list[Path]) -> str | None:
    hol_dir_set = {d.resolve() for d in hol_dirs}
    dirs = list(hol_dirs)
    for sub in ("src", "compiler", "targets"):
        p = (root / sub).resolve()
        if p.is_dir():
            if sub == "compiler":
                hol_dir_set.add(p)
            if p not in dirs:
                dirs.append(p)
    seen: set[Path] = set()
    for base in dirs:
        for f in sorted(base.rglob("*")):
            if not f.is_file() or ".hol" in f.parts or f in seen:
                continue
            if f.suffix.lower() in BANNED_C_SUFFIXES:
                return f"BANNED_C_SOURCE ({f.relative_to(root)})"
            if f.name == "Holmakefile":
                seen.add(f)
                bad_hm = validate_holmakefile(f, root, hol_dir_set)
                if bad_hm:
                    return bad_hm
                continue
            in_hol_dir = any(f.resolve().parent == hd or hd in f.resolve().parents for hd in hol_dir_set)
            if in_hol_dir and f.suffix not in ALLOWED_HOL_DIR_SUFFIXES:
                return f"UNEXPECTED_HOL_FILE ({f.relative_to(root)})"
            if f.suffix not in SOURCE_SUFFIXES:
                continue
            seen.add(f)
            txt = f.read_text(errors="replace")
            if HARDCODED_DEV_PATH_RE.search(txt):
                return f"HARDCODED_DEV_PATH ({f.relative_to(root)})"
            if CHEAT_RE.search(txt):
                return f"CHEAT_FOUND ({f.relative_to(root)})"
            if f.name in EXPORT_LIB_NAMES and f.parent == (root / "targets" / "linux_arm64" / "hol4"):
                # Still strictly ban all proof-forgery/axiom/SMT primitives even in export helper
                stripped = re.sub(r"\bopenOut\b", "", txt)
                m = FORBIDDEN_RAW_RE.search(stripped)
                if m:
                    return f"FORBIDDEN_PRIMITIVE ({m.group(0)} in {f.relative_to(root)})"
                continue
            m = FORBIDDEN_RAW_RE.search(txt)
            if m:
                return f"FORBIDDEN_PRIMITIVE ({m.group(0)} in {f.relative_to(root)})"
            if FORBIDDEN_CODE_RE.search(txt):
                mc = FORBIDDEN_CODE_RE.search(strip_sml_comments(txt))
                if mc:
                    return f"FORBIDDEN_PRIMITIVE ({mc.group(0)} in {f.relative_to(root)})"

    # Scan parent example directories for banned C/C++ sources (not just hol4/ subdirectories)
    extra_c_dirs: set[Path] = set()
    for hd in hol_dir_set:
        if hd.name == "hol4" and hd.parent != root and root in hd.parent.parents:
            extra_c_dirs.add(hd.parent)
    for base in sorted(extra_c_dirs):
        for f in sorted(base.rglob("*")):
            if not f.is_file() or ".hol" in f.parts:
                continue
            if f.suffix.lower() in BANNED_C_SUFFIXES:
                return f"BANNED_C_SOURCE ({f.relative_to(root)})"

    # Scan top-level repo configs/docs, scripts/ (including extensionless scripts), and targets/ shim/ld files
    dev_path_files: list[Path] = []
    for name in ("Makefile", "AGENTS.md", "README.md"):
        p = root / name
        if p.is_file():
            dev_path_files.append(p)
    scripts_dir = root / "scripts"
    if scripts_dir.is_dir():
        for f in sorted(scripts_dir.rglob("*")):
            if f.is_file() and "__pycache__" not in f.parts and f.suffix.lower() not in (".pyc", ".pyo"):
                dev_path_files.append(f)
    targets_dir = root / "targets"
    if targets_dir.is_dir():
        for f in sorted(targets_dir.rglob("*")):
            if f.is_file() and ".hol" not in f.parts and f.suffix in (".sh", ".S", ".s", ".ld"):
                dev_path_files.append(f)
    self_path = Path(__file__).resolve()
    for f in dev_path_files:
        txt = f.read_text(errors="replace")
        if f.resolve() == self_path:
            lines = [ln for ln in txt.splitlines() if "HARDCODED_DEV_PATH_RE = re.compile" not in ln]
            txt = "\n".join(lines)
        if HARDCODED_DEV_PATH_RE.search(txt):
            return f"HARDCODED_DEV_PATH ({f.relative_to(root)})"
    return None


def find_hol_heap(hol_dir: Path) -> tuple[str | None, str | None]:
    cakeml = os.environ.get("CAKEMLDIR")
    hm = hol_dir / "Holmakefile"
    if not hm.is_file():
        return None, None
    heap_tpl = None
    for line in hm.read_text(errors="replace").splitlines():
        s = line.strip()
        if s.startswith("HOLHEAP") and "=" in s:
            heap_tpl = s.split("=", 1)[1].strip()
    if heap_tpl:
        if not heap_tpl.startswith("$(CAKEMLDIR)/") or ".." in Path(heap_tpl).parts:
            return None, f"UNSAFE_HOLHEAP ({heap_tpl})"
        if cakeml:
            cakeml_root = Path(cakeml).resolve()
            cand = Path(heap_tpl.replace("$(CAKEMLDIR)", cakeml)).resolve()
            if cakeml_root not in cand.parents:
                return None, f"UNSAFE_HOLHEAP ({heap_tpl} resolves outside CAKEMLDIR)"
            if cand.is_file():
                return str(cand), None
    return None, None


def main(argv: list[str]) -> int:
    manifest_arg: str | None = None
    positional: list[str] = []
    i = 1
    while i < len(argv):
        if argv[i] == "--manifest" and i + 1 < len(argv):
            manifest_arg = argv[i + 1]
            i += 2
        elif argv[i] == "--skip-holmake":
            return fail("SKIP_HOLMAKE_DISALLOWED (Holmake replay is mandatory)")
        else:
            positional.append(argv[i])
            i += 1

    root = (Path(positional[0]) if positional else SCRIPTS_DIR.parent).resolve()
    if not manifest_arg:
        return fail("MISSING_MANIFEST_ARG (pass --manifest <path/to/GATE.manifest>)")
    manifest = Path(manifest_arg)
    if not manifest.is_absolute():
        manifest = (root / manifest).resolve()
    if not manifest.is_file():
        return fail(f"MANIFEST_MISSING ({manifest})")

    try:
        m = read_manifest(manifest)
        hol_dir = inside(root, m["holmake_dir"])
        rt_hol_dir = inside(root, m["runtime_holmake_dir"])
        spec_dir = inside(root, m["spec_dir"]) if m.get("spec_dir") else hol_dir
        expected_compiler_dir = (root / "compiler").resolve()
        if m.get("compiler_dir"):
            compiler_dir = inside(root, m["compiler_dir"])
            if compiler_dir != expected_compiler_dir:
                raise ValueError(f"compiler_dir must be 'compiler', got {m['compiler_dir']!r}")
        else:
            compiler_dir = None
        src_dir = inside(root, "src")
        binary = inside(root, m["binary"])
        hash_file = inside(root, m["hash_file"])
        spec_hashes_file = inside(root, m["spec_hashes"])
        catalog_file = inside(root, m["theorem_catalog"]) if m.get("theorem_catalog") else None
    except ValueError as e:
        return fail(f"BAD_MANIFEST ({e})")

    if not hol_dir.is_dir() or not rt_hol_dir.is_dir() or not src_dir.is_dir() or not spec_dir.is_dir():
        return fail("HOLMAKE_DIR_MISSING")

    bad_spec = verify_pinned_specs(root, spec_hashes_file, m, hol_dir, rt_hol_dir, spec_dir)
    if bad_spec:
        return fail(bad_spec)

    hol_dirs: list[Path] = []
    for d in (
        src_dir,
        (root / "targets" / "linux_arm64" / "hol4").resolve(),
        (root / "targets" / "baremetal_arm64" / "hol4").resolve(),
        (root / "compiler").resolve(),
        rt_hol_dir,
        spec_dir,
        hol_dir,
    ):
        if d.is_dir() and d not in hol_dirs:
            hol_dirs.append(d)
    if compiler_dir is not None and not compiler_dir.is_dir():
        return fail("COMPILER_DIR_MISSING")
    bad_src = scan_forbidden_sources(root, hol_dirs)
    if bad_src:
        return fail(bad_src)

    holmake = shutil.which("Holmake")
    if holmake is None:
        return fail("HOL4_NOT_INSTALLED (Holmake not on PATH)")

    # Force fresh compilation of the example's spec & audit theories from SHA-256 verified sources
    # (prevents backdated .dat mtime spoofing on example specs/proofs).
    def clean_theory_objs(d: Path, thy_name: str) -> None:
        objs = d / ".hol" / "objs"
        if not objs.is_dir():
            return
        for ext in ("dat", "sml", "sig", "uo", "ui"):
            p = objs / f"{thy_name}Theory.{ext}"
            if p.is_file():
                p.unlink()

    if compiler_dir is not None:
        clean_theory_objs(compiler_dir, "hol2panV2Core")
        clean_theory_objs(compiler_dir, "hol2panArena")
    clean_theory_objs(spec_dir, m["spec_theory"])
    clean_theory_objs(spec_dir, m["prog_theory"])
    clean_theory_objs(spec_dir, m["compile_theory"])
    clean_theory_objs(hol_dir, m["prog_theory"])
    clean_theory_objs(hol_dir, m["compile_theory"])
    clean_theory_objs(hol_dir, m["audit_theory"])

    build_seq: list[tuple[Path, str]] = [(src_dir, "SRC")]
    linux_rt = (root / "targets" / "linux_arm64" / "hol4").resolve()
    if linux_rt.is_dir() and linux_rt != rt_hol_dir:
        build_seq.append((linux_rt, "LINUX_RUNTIME"))
    build_seq.append((rt_hol_dir, "RUNTIME"))
    if compiler_dir is not None:
        build_seq.append((compiler_dir, "COMPILER"))
    if spec_dir != hol_dir:
        build_seq.append((spec_dir, "SPEC"))
    build_seq.append((hol_dir, "KERNEL"))
    for d, label in build_seq:
        rr = subprocess.run([holmake, "--qof", "-j", "1", "--no_prereqs"], cwd=d)
        if rr.returncode != 0:
            return fail(f"{label}_HOLMAKE_FAILED (exit {rr.returncode})")

    bad_spec_after = verify_pinned_specs(root, spec_hashes_file, m, hol_dir, rt_hol_dir, spec_dir)
    if bad_spec_after:
        return fail(bad_spec_after)

    bad_src_after = scan_forbidden_sources(root, hol_dirs)
    if bad_src_after:
        return fail(bad_src_after)

    bad_gen_thy = verify_generated_theories(root, hol_dirs)
    if bad_gen_thy:
        return fail(bad_gen_thy)

    hol_bin = shutil.which("hol")
    if hol_bin is None:
        return fail("HOL4_NOT_INSTALLED (hol not on PATH)")

    audit_script = SCRIPTS_DIR / "hol_audit.sml"
    if not audit_script.is_file():
        return fail("AUDIT_SCRIPT_MISSING (scripts/hol_audit.sml)")

    heap, heap_err = find_hol_heap(hol_dir)
    if heap_err:
        return fail(heap_err)

    baremetal = m["target_mode"].startswith("baremetal")
    with tempfile.TemporaryDirectory(prefix="hol2pan-audit-") as tmp:
        out_dir = Path(tmp)
        audit_nonce = secrets.token_hex(16)
        env = dict(os.environ)
        env.update(
            {
                "HOL2PAN_AUDIT_TARGET": m["target_mode"],
                "HOL2PAN_AUDIT_THEORY": m["audit_theory"],
                "HOL2PAN_AUDIT_THEOREM": m["audit_theorem"],
                "HOL2PAN_AUDIT_NONVAC_THEOREM": m["nonvacuous_theorem"],
                "HOL2PAN_AUDIT_SPEC_THY": m["spec_theory"],
                "HOL2PAN_AUDIT_SPEC_RUN": m["spec_run_const"],
                "HOL2PAN_AUDIT_SPEC_STEP": m["spec_step_const"],
                "HOL2PAN_AUDIT_PROG_THY": m["prog_theory"],
                "HOL2PAN_AUDIT_WCET_THEOREM": m["wcet_theorem"],
                "HOL2PAN_AUDIT_CONTRACT_THY": m["contract_theory"],
                "HOL2PAN_AUDIT_COMPILE_THY": m["compile_theory"],
                "HOL2PAN_AUDIT_CODE_PREFIX": m["code_prefix"],
                "HOL2PAN_AUDIT_SHIM_THY": m["shim_theory"],
                "HOL2PAN_AUDIT_OUT_DIR": str(out_dir),
                "HOL2PAN_AUDIT_NONCE": audit_nonce,
                "HOL2PAN_AUDIT_COMPILER": "1" if compiler_dir is not None else "0",
            }
        )
        hol_cmd = [hol_bin, "--zero"]
        if heap:
            hol_cmd.append(f"--holstate={heap}")
        ar = subprocess.run(
            hol_cmd,
            cwd=hol_dir,
            env=env,
            stdin=audit_script.open("rb"),
            capture_output=True,
            text=True,
        )
        if ar.returncode != 0 or f"AUDIT_OK nonce={audit_nonce}" not in ar.stdout:
            detail = [ln.strip() for ln in (ar.stderr + "\n" + ar.stdout).splitlines() if ln.strip()]
            msg = detail[-1] if detail else f"exit {ar.returncode}"
            return fail(f"HOL_AUDIT_FAILED ({msg})")

        needed_bins = [
            "theorem_veneers.bin",
            "theorem_code.bin",
            "theorem_shim.bin",
            "theorem_data.bin",
        ]
        for bn in needed_bins:
            p = out_dir / bn
            if not p.is_file() or p.stat().st_size == 0:
                return fail(f"HOL_AUDIT_MISSING_BYTES ({bn})")

        layout_file = out_dir / "theorem_layout.txt"
        if not layout_file.is_file() or layout_file.stat().st_size == 0:
            return fail("HOL_AUDIT_MISSING_LAYOUT (theorem_layout.txt)")

        t_veneers = (out_dir / "theorem_veneers.bin").read_bytes()
        t_code = (out_dir / "theorem_code.bin").read_bytes()
        t_shim = (out_dir / "theorem_shim.bin").read_bytes()
        t_data = (out_dir / "theorem_data.bin").read_bytes()
        layout_text = layout_file.read_text()

        if catalog_file is not None:
            catalog_script = SCRIPTS_DIR / "export_theorem_catalog.sml"
            if not catalog_script.is_file():
                return fail("CATALOG_SCRIPT_MISSING (scripts/export_theorem_catalog.sml)")
            if not catalog_file.is_file():
                return fail(f"THEOREM_CATALOG_MISSING ({m['theorem_catalog']})")
            gen_catalog = out_dir / "THEOREM_CATALOG.md"
            cat_env = dict(os.environ)
            cat_env.pop("HOL2PAN_CATALOG_CHECKPOINT", None)
            cat_env.pop("HOL2PAN_CATALOG_THEORIES", None)
            cat_env.pop("HOL2PAN_CATALOG_LOADPATHS", None)
            cat_env["HOL2PAN_CATALOG_OUT"] = str(gen_catalog)
            if m.get("theorem_catalog_roots"):
                roots = [r.strip() for r in re.split(r"[,\s]+", m["theorem_catalog_roots"]) if r.strip()]
                if m["audit_theory"] not in roots:
                    return fail("THEOREM_CATALOG_MISSING_AUDIT_ROOT")
                cat_env["HOL2PAN_CATALOG_THEORIES"] = ",".join(roots)
                lp_dirs: list[Path] = []
                ex_root = root / "examples"
                if ex_root.is_dir():
                    for hd in sorted(ex_root.rglob("hol4")):
                        if hd.is_dir():
                            lp_dirs.append(hd.resolve())
                for d in hol_dirs:
                    if d not in lp_dirs:
                        lp_dirs.append(d)
                cat_env["HOL2PAN_CATALOG_LOADPATHS"] = ":".join(str(p) for p in lp_dirs)
            else:
                cat_env["HOL2PAN_AUDIT_THEORY"] = m["audit_theory"]
            cr = subprocess.run(
                hol_cmd,
                cwd=hol_dir,
                env=cat_env,
                stdin=catalog_script.open("rb"),
                capture_output=True,
                text=True,
            )
            if cr.returncode != 0 or "CATALOG_EXPORT_OK" not in cr.stdout or not gen_catalog.is_file():
                detail = (cr.stderr or cr.stdout).strip().splitlines()
                msg = detail[-1] if detail else f"exit {cr.returncode}"
                return fail(f"CATALOG_EXPORT_FAILED ({msg})")
            if catalog_file.read_bytes() != gen_catalog.read_bytes():
                return fail(f"THEOREM_CATALOG_MISMATCH ({m['theorem_catalog']})")

    if not hash_file.is_file():
        return fail("HASH_FILE_MISSING")
    want = hash_file.read_text().strip()
    if not HEX64.match(want):
        return fail("HASH_FILE_MALFORMED")
    if not binary.is_file():
        return fail("BINARY_MISSING")
    got = hashlib.sha256(binary.read_bytes()).hexdigest()
    if got != want:
        return fail(f"HASH_MISMATCH (binary {got} != pinned {want})")

    try:
        layout = elf64_check.parse_layout(layout_text, baremetal=baremetal)
        info = elf64_check.verify_kernel_elf(
            binary, t_veneers, t_code, t_shim, t_data, layout, baremetal=baremetal
        )
    except elf64_check.ElfError as e:
        return fail(f"ELF_CHECK_FAILED ({e})")

    wcet_ticks = layout.get("wcet_ticks", -1)
    print(
        f"end_to_end=true sha256={got} "
        f"wcet_ticks={wcet_ticks} "
        f"exec_bytes={info['exec_bytes_total']} "
        f"code_bytes={info['code_bytes']} "
        f"shim_bytes={info['shim_bytes']} "
        f"gap_bytes={info['unverified_exec_gap_bytes']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
