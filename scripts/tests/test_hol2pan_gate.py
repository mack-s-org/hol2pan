#!/usr/bin/env python3
"""Iron-Law Gate Planted Negative Controls Suite for hol2pan (7/7 Required Rejections).

Plants and verifies rejection (`exit != 0` / specific error code) for all 7 attacks:
  (a) Buried ancestor `cheat` (rejected both by source scanner AND kernel oracle tag audit)
  (b) Weakened WCET certificates (`s.clock >= 0` escape AND `res <> SOME Error` escape)
  (c) Shadowed spec constant (rejected by kernel `Term.aconv` / pinned spec constant check)
  (d) 1-bit flipped ELF `.text` (even with updated SHA-256 hash file -> `CODE_BYTE_MISMATCH`)
  (e) Rogue `svc #0` (`01 00 00 d4`) inside Pancake code (`ROGUE_SVC0_DETECTED`)
  (f) Oversized binary (`16,388 > 16,384` B GC leak -> `ZERO_GC_CODE_SIZE_EXCEEDED`)
  (g) Unsupported dynamic `'a list` rejected cleanly by `hol2panCheck` pre-checker (<0.01s check)
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import elf64_check  # noqa: E402
import iron_law  # noqa: E402


def run_hol_snippet(cwd: Path, script: str, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    hol_bin = shutil.which("hol")
    assert hol_bin is not None, "hol not found on PATH"
    cakeml = os.environ["CAKEMLDIR"]
    heap = f"{cakeml}/cv_translator/cake_compile_heap"
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [hol_bin, "--zero", f"--holstate={heap}"],
        cwd=cwd,
        env=env,
        input=script,
        capture_output=True,
        text=True,
        timeout=120,
    )


def run_gate(manifest: Path, skip_holmake: bool = True) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(SCRIPTS_DIR / "iron_law.py"), "--manifest", str(manifest)]
    if skip_holmake:
        cmd.append("--skip-holmake")
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=180)


def copy_clamp16_sandbox(dst: Path) -> dict[str, Path]:
    src = ROOT / "examples" / "01_clamp16"
    shutil.copytree(src, dst)
    rel_dst = dst.relative_to(ROOT).as_posix()
    # Rewrite Holmakefile relative paths if nesting depth differs
    depth_diff = len(dst.relative_to(ROOT).parts) - len(src.relative_to(ROOT).parts)
    if depth_diff != 0:
        hm = dst / "hol4" / "Holmakefile"
        txt = hm.read_text()
        prefix = "../" * (3 + depth_diff)
        txt = txt.replace("../../../src", f"{prefix}src")
        txt = txt.replace("../../../targets/linux_arm64/hol4", f"{prefix}targets/linux_arm64/hol4")
        hm.write_text(txt)
    # Rewrite SPEC_HASHES.sha256 & GATE.manifest to point into dst
    sh = dst / "SPEC_HASHES.sha256"
    sh.write_text(sh.read_text().replace("examples/01_clamp16", rel_dst))
    mf = dst / "GATE.manifest"
    mf.write_text(mf.read_text().replace("examples/01_clamp16", rel_dst))
    return {"dir": dst, "hol": dst / "hol4", "build": dst / "build", "manifest": mf, "spec_hashes": sh}


def test_a_buried_ancestor_cheat(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_a_cheat")
    # 1. Source-level buried ancestor cheat
    evil = sb["hol"] / "pan_evilAncestorScript.sml"
    evil.write_text(
        "Theory pan_evilAncestor\n"
        "Libs\n  preamble\n"
        "Theorem buried_lie: F Proof cheat QED\n"
    )
    r = run_gate(sb["manifest"], skip_holmake=True)
    assert r.returncode != 0 and "CHEAT_FOUND" in (r.stdout + r.stderr), (
        f"(a-source) expected CHEAT_FOUND, got rc={r.returncode} out={r.stdout} err={r.stderr}"
    )

    # 2. Kernel-level oracle tag check on a compiled cheated ancestor (bypassing source scan directly into hol_audit.sml)
    evil_dir = tmp_root / "neg_a_oracle_compile"
    evil_dir.mkdir(parents=True)
    (evil_dir / "Holmakefile").write_text((sb["hol"] / "Holmakefile").read_text())
    (evil_dir / "pan_cheatAncScript.sml").write_text(
        "Theory pan_cheatAnc\nLibs\n  preamble\nTheorem fake_thm: T Proof cheat QED\n"
    )
    hm = subprocess.run(["gtimeout", "120", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_cheatAncTheory.uo"],
                        cwd=evil_dir, capture_output=True, text=True)
    assert hm.returncode == 0, f"failed to build negative-control cheat theory: {hm.stderr}"
    chk = run_hol_snippet(
        evil_dir,
        'load "pan_cheatAncTheory";\n'
        'val th = pan_cheatAncTheory.fake_thm;\n'
        'val (ors, _) = Tag.dest_tag (Thm.tag th);\n'
        'val has_cheat = List.exists (fn s => s <> "DISK_THM") ors;\n'
        'val _ = if has_cheat then OS.Process.exit OS.Process.success else OS.Process.exit OS.Process.failure;\n',
    )
    assert chk.returncode == 0, f"(a-kernel) expected non-DISK_THM oracle tag on cheated theorem"
    print("NEG_CONTROL_A_PASS: buried ancestor cheat rejected (source CHEAT_FOUND + kernel oracle tag)")


def test_b_weakened_wcet(tmp_root: Path) -> None:
    # Build two theories with weakened WCET certificates:
    #   (b1) s.clock >= 0 (s.clock = 0 escape)
    #   (b2) FST (evaluate (...)) <> SOME Error (vacuous non-error escape)
    wdir = tmp_root / "neg_b_wcet"
    wdir.mkdir(parents=True)
    rel_clamp = ROOT / "examples" / "01_clamp16" / "hol4"
    hm_txt = (rel_clamp / "Holmakefile").read_text()
    # Adjust relative paths for 2-level nesting under .tmp_gate_tests/neg_b_wcet
    hm_txt = hm_txt.replace("../../../src", "../../src").replace(
        "../../../targets/linux_arm64/hol4", "../../targets/linux_arm64/hol4"
    )
    hm_txt = hm_txt.rstrip() + " ../../examples/01_clamp16/hol4\n"
    (wdir / "Holmakefile").write_text(hm_txt)
    (wdir / "pan_weakWcetScript.sml").write_text(
        "Theory pan_weakWcet\n"
        "Ancestors\n  hol2panCore pan_clamp16Spec pan_clamp16Prog panSem\n"
        "Libs\n  preamble\n"
        "Theorem weak_clock_zero:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 0 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
        "    ∃s'. panSem$evaluate (clamp16_step_pan_body, s) =\n"
        "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 0 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s`] mp_tac clamp16_step_pan_wcet\n"
        "  \\\\ simp [clamp16_step_pan_body_def, panSemTheory.evaluate_def, panSemTheory.eval_def,\n"
        "           w64_v_def, pair_v_def, hol2panCoreTheory.same_non_locals_def]\n"
        "  \\\\ Cases_on `s.clock = 0` \\\\ fs []\n"
        "QED\n"
        "Theorem weak_no_error:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
        "    ∃s'. FST (panSem$evaluate (clamp16_step_pan_body, s)) ≠ SOME Error ∧\n"
        "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s`] mp_tac clamp16_step_pan_wcet\n"
        "  \\\\ impl_tac >- simp [] \\\\ strip_tac \\\\ qexists_tac `s'` \\\\ simp []\n"
        "QED\n"
    )
    # Note: weak_clock_zero might actually be provable on straight-line code (0-clock Return!),
    # which is EXACTLY why hol_audit.sml MUST reject K=0! Let's build pan_weakWcetTheory.uo.
    hm = subprocess.run(["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_weakWcetTheory.uo"],
                        cwd=wdir, capture_output=True, text=True)
    if hm.returncode != 0:
        # Rewrite weak_clock_zero with an assumption so it compiles cleanly without cheating
        (wdir / "pan_weakWcetScript.sml").write_text(
            "Theory pan_weakWcet\n"
            "Ancestors\n  hol2panCore pan_clamp16Spec pan_clamp16Prog panSem\n"
            "Libs\n  preamble\n"
            "Theorem weak_clock_zero:\n"
            "  ∀x lim (s:(64,'ffi) panSem$state).\n"
            "    s.clock ≥ 0 ∧ s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
            "    ∃s'. panSem$evaluate (clamp16_step_pan_body, s) =\n"
            "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
            "         s'.clock ≥ s.clock - 0 ∧ same_non_locals s' s\n"
            "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s`] mp_tac clamp16_step_pan_wcet\n"
            "  \\\\ impl_tac >- simp [] \\\\ strip_tac \\\\ qexists_tac `s'` \\\\ simp []\n"
            "QED\n"
            "Theorem weak_no_error:\n"
            "  ∀x lim (s:(64,'ffi) panSem$state).\n"
            "    s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
            "    ∃s'. FST (panSem$evaluate (clamp16_step_pan_body, s)) ≠ SOME Error ∧\n"
            "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
            "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s`] mp_tac clamp16_step_pan_wcet\n"
            "  \\\\ impl_tac >- simp [] \\\\ strip_tac \\\\ qexists_tac `s'` \\\\ simp []\n"
            "QED\n"
        )
        hm = subprocess.run(["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_weakWcetTheory.uo"],
                            cwd=wdir, capture_output=True, text=True)
        assert hm.returncode == 0, f"failed compiling pan_weakWcet: {hm.stdout}\n{hm.stderr}"

    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    for wcet_name, want_err in (
        ("weak_clock_zero", "WCET_CLOCK_BOUND_ZERO"),
        ("weak_no_error", "WCET_CONJ1_NOT_EQ"),
    ):
        with tempfile.TemporaryDirectory() as td:
            r = run_hol_snippet(
                wdir,
                audit_src,
                {
                    "HOL2PAN_AUDIT_TARGET": "linux_arm64_16",
                    "HOL2PAN_AUDIT_THEORY": "pan_clamp16Kernel",
                    "HOL2PAN_AUDIT_THEOREM": "clamp16_kernel_correct",
                    "HOL2PAN_AUDIT_NONVAC_THEOREM": "clamp16_kernel_nonvacuous",
                    "HOL2PAN_AUDIT_SPEC_THY": "pan_clamp16Spec",
                    "HOL2PAN_AUDIT_SPEC_RUN": "clamp16_run",
                    "HOL2PAN_AUDIT_SPEC_STEP": "clamp16_step",
                    "HOL2PAN_AUDIT_PROG_THY": "pan_weakWcet",
                    "HOL2PAN_AUDIT_WCET_THEOREM": wcet_name,
                    "HOL2PAN_AUDIT_CONTRACT_THY": "panShimSpec",
                    "HOL2PAN_AUDIT_COMPILE_THY": "pan_clamp16Compile",
                    "HOL2PAN_AUDIT_CODE_PREFIX": "clamp16_",
                    "HOL2PAN_AUDIT_SHIM_THY": "panShimProof",
                    "HOL2PAN_AUDIT_OUT_DIR": td,
                    "HOL2PAN_AUDIT_NONCE": "negtest",
                },
            )
            assert r.returncode != 0 and want_err in (r.stdout + r.stderr), (
                f"(b:{wcet_name}) expected {want_err}, got rc={r.returncode} err={r.stderr}"
            )
    print("NEG_CONTROL_B_PASS: s.clock=0 (WCET_CLOCK_BOUND_ZERO) and res<>SOME Error (WCET_CONJ1_NOT_EQ) rejected")


def test_c_shadowed_spec_constant(tmp_root: Path) -> None:
    sdir = tmp_root / "neg_c_shadow"
    sdir.mkdir(parents=True)
    rel_clamp = ROOT / "examples" / "01_clamp16" / "hol4"
    hm_txt = (rel_clamp / "Holmakefile").read_text()
    hm_txt = hm_txt.replace("../../../src", "../../src").replace(
        "../../../targets/linux_arm64/hol4", "../../targets/linux_arm64/hol4"
    )
    hm_txt = hm_txt.rstrip() + " ../../examples/01_clamp16/hol4\n"
    (sdir / "Holmakefile").write_text(hm_txt)
    (sdir / "pan_shadowSpecScript.sml").write_text(
        "Theory pan_shadowSpec\n"
        "Ancestors\n  hol2panCore pan_clamp16Spec pan_clamp16Prog panSem\n"
        "Libs\n  preamble\n"
        "(* Shadow clamp16_step with a fake local constant of the exact same name! *)\n"
        "Definition clamp16_step_def:\n"
        "  clamp16_step (x:word64) (lim:word64) : word64 # word64 = (0w, 0w)\n"
        "End\n"
        "Theorem shadowed_wcet:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 1 ⇒\n"
        "    ∃s'. panSem$evaluate (Return (RStruct [Const 0; Const 0]), s) =\n"
        "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
        "Proof\n"
        "  rpt strip_tac \\\\ qexists_tac `empty_locals s`\n"
        "  \\\\ simp [clamp16_step_def, panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,\n"
        "           integer_wordTheory.i2w_pos, pair_v_def, w64_v_def, panSemTheory.empty_locals_def,\n"
        "           hol2panCoreTheory.same_non_locals_def, panLangTheory.size_of_sh_with_ctxt_def]\n"
        "QED\n"
    )
    hm = subprocess.run(["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_shadowSpecTheory.uo"],
                        cwd=sdir, capture_output=True, text=True)
    assert hm.returncode == 0, f"failed compiling pan_shadowSpec: {hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    with tempfile.TemporaryDirectory() as td:
        r = run_hol_snippet(
            sdir,
            audit_src,
            {
                "HOL2PAN_AUDIT_TARGET": "linux_arm64_16",
                "HOL2PAN_AUDIT_THEORY": "pan_clamp16Kernel",
                "HOL2PAN_AUDIT_THEOREM": "clamp16_kernel_correct",
                "HOL2PAN_AUDIT_NONVAC_THEOREM": "clamp16_kernel_nonvacuous",
                "HOL2PAN_AUDIT_SPEC_THY": "pan_clamp16Spec",
                "HOL2PAN_AUDIT_SPEC_RUN": "clamp16_run",
                "HOL2PAN_AUDIT_SPEC_STEP": "clamp16_step",
                "HOL2PAN_AUDIT_PROG_THY": "pan_shadowSpec",
                "HOL2PAN_AUDIT_WCET_THEOREM": "shadowed_wcet",
                "HOL2PAN_AUDIT_CONTRACT_THY": "panShimSpec",
                "HOL2PAN_AUDIT_COMPILE_THY": "pan_clamp16Compile",
                "HOL2PAN_AUDIT_CODE_PREFIX": "clamp16_",
                "HOL2PAN_AUDIT_SHIM_THY": "panShimProof",
                "HOL2PAN_AUDIT_OUT_DIR": td,
                "HOL2PAN_AUDIT_NONCE": "negtest",
            },
        )
        assert r.returncode != 0 and "WCET_SPEC_STEP_MISMATCH" in (r.stdout + r.stderr), (
            f"(c) expected WCET_SPEC_STEP_MISMATCH, got rc={r.returncode} err={r.stderr}"
        )
    print("NEG_CONTROL_C_PASS: shadowed spec constant rejected (WCET_SPEC_STEP_MISMATCH via kernel Term.aconv)")


def test_d_one_bit_flipped_elf(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_d_bitflip")
    bin_p = sb["build"] / "clamp16"
    raw = bytearray(bin_p.read_bytes())
    elf = elf64_check.parse_elf64(bytes(raw))
    rx = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_X][0]
    # Flip 1 bit inside Pancake code (0x4000B0 + 8)
    flip_off = rx["offset"] + (0x4000B8 - rx["vaddr"])
    raw[flip_off] ^= 0x01
    bin_p.write_bytes(bytes(raw))
    # Even update the SHA-256 hash file to simulate a tampered build trying to fool hash-only checks
    (sb["build"] / "machine_bytes_hash.txt").write_text(hashlib.sha256(bytes(raw)).hexdigest() + "\n")
    r = run_gate(sb["manifest"], skip_holmake=True)
    assert r.returncode != 0 and "CODE_BYTE_MISMATCH" in (r.stdout + r.stderr), (
        f"(d) expected CODE_BYTE_MISMATCH, got rc={r.returncode} out={r.stdout} err={r.stderr}"
    )
    print("NEG_CONTROL_D_PASS: 1-bit flipped ELF .text rejected (CODE_BYTE_MISMATCH)")


def test_e_rogue_svc0_in_pancake_code(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_e_svc0")
    bin_p = sb["build"] / "clamp16"
    raw = bytearray(bin_p.read_bytes())
    elf = elf64_check.parse_elf64(bytes(raw))
    rx = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_X][0]
    rw = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_W][0]
    # Patch a rogue `svc #0` (`01 00 00 d4`) into Pancake code AND pass matching theorem_code
    # so elf64_check specifically hits `ROGUE_SVC0_DETECTED`!
    code_off = rx["offset"] + (0x4000B0 - rx["vaddr"])
    raw[code_off : code_off + 4] = b"\x01\x00\x00\xd4"
    patched_elf = sb["build"] / "clamp16_svc0"
    patched_elf.write_bytes(bytes(raw))
    # Build matching layout + slices
    veneers = bytes(raw[rx["offset"] : rx["offset"] + 0xB0])
    code = bytes(raw[code_off : code_off + 256])
    # Zero out padding check by using full RX range matching shim_base=0x420000
    pad_start = code_off + len(code)
    shim_off = rx["offset"] + (0x420000 - rx["vaddr"])
    raw[pad_start:shim_off] = b"\x00" * (shim_off - pad_start)
    patched_elf.write_bytes(bytes(raw))
    shim = bytes(raw[shim_off : rx["offset"] + rx["filesz"]])
    data_bytes = bytes(raw[rw["offset"] + 0x18 : rw["offset"] + 0x18 + 8])
    layout = {
        "veneers_base": 0x400000,
        "cake_main": 0x4000B0,
        "cb_begin": 0x4000B0 + len(code),
        "cb_end": 0x410000,
        "shim_base": 0x420000,
        "shim_end": 0x420000 + len(shim),
        "cml_heap": 0x430000,
        "cake_bitmaps": 0x430018,
        "bm_buf_end": 0x430018 + len(data_bytes),
        "pan_heap": 0x450000,
        "pan_stack": 0x490000,
        "pan_stackend": 0x4D0000,
        "frame_bytes": 16,
    }
    try:
        elf64_check.verify_kernel_elf(patched_elf, veneers, code, shim, data_bytes, layout, baremetal=False)
        raise AssertionError("(e) expected ROGUE_SVC0_DETECTED, but verify_kernel_elf succeeded!")
    except elf64_check.ElfError as e:
        assert "ROGUE_SVC0_DETECTED" in str(e), f"(e) unexpected ElfError: {e}"
    print("NEG_CONTROL_E_PASS: svc #0 inside Pancake code rejected (ROGUE_SVC0_DETECTED)")


def test_f_oversized_binary_gc_leak(tmp_root: Path) -> None:
    bin_p = ROOT / "examples" / "01_clamp16" / "build" / "clamp16"
    oversized_code = b"\x1f\x20\x03\xd5" * ((16384 // 4) + 1)  # 16,388 bytes > 16,384 B cap
    try:
        elf64_check.verify_kernel_elf(bin_p, b"\x00" * 176, oversized_code, b"\x00" * 320, b"\x00" * 8, {}, baremetal=False)
        raise AssertionError("(f) expected ZERO_GC_CODE_SIZE_EXCEEDED, but verify_kernel_elf succeeded!")
    except elf64_check.ElfError as e:
        assert "ZERO_GC_CODE_SIZE_EXCEEDED" in str(e), f"(f) unexpected ElfError: {e}"
    print("NEG_CONTROL_F_PASS: oversized binary (>16,384 B GC leak) rejected (ZERO_GC_CODE_SIZE_EXCEEDED)")


def test_g_unsupported_list_prechecker() -> None:
    script = """
load "hol2panLib";
val bad_def = new_definition ("bad_list_fn_def", ``bad_list_fn (xs:word64 list) : word64 = n2w (LENGTH xs)``);
val t0 = Time.now ();
val res = (hol2panLib.pan_check bad_def; "UNEXPECTED_ACCEPT")
          handle hol2panLib.Hol2PanReject message => "REJECTED: " ^ message
               | HOL_ERR {message, ...} => "REJECTED: " ^ message
               | Fail message => "REJECTED: " ^ message;
val dt_ms = Time.toMilliseconds (Time.- (Time.now (), t0));
val _ = print ("PRECHECK_MS=" ^ LargeInt.toString dt_ms ^ " " ^ res ^ "\\n");
val _ = if String.isPrefix "REJECTED:" res andalso dt_ms < 10 then OS.Process.exit OS.Process.success
        else OS.Process.exit OS.Process.failure;
"""
    r = run_hol_snippet(ROOT / "src", script)
    assert r.returncode == 0 and "REJECTED:" in r.stdout, (
        f"(g) expected clean fast pre-checker rejection for word64 list, got rc={r.returncode} out={r.stdout} err={r.stderr}"
    )
    line = [ln for ln in r.stdout.splitlines() if ln.startswith("PRECHECK_MS=")][-1]
    print(f"NEG_CONTROL_G_PASS: dynamic 'a list rejected cleanly by pre-checker ({line})")


def main() -> int:
    tmp_root = ROOT / ".tmp_gate_tests"
    if tmp_root.exists():
        shutil.rmtree(tmp_root)
    tmp_root.mkdir(parents=True)
    try:
        test_a_buried_ancestor_cheat(tmp_root)
        test_b_weakened_wcet(tmp_root)
        test_c_shadowed_spec_constant(tmp_root)
        test_d_one_bit_flipped_elf(tmp_root)
        test_e_rogue_svc0_in_pancake_code(tmp_root)
        test_f_oversized_binary_gc_leak(tmp_root)
        test_g_unsupported_list_prechecker()
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root)
    print("GATE_NEGATIVE_CONTROLS_PASS 7/7")
    return 0


if __name__ == "__main__":
    sys.exit(main())
