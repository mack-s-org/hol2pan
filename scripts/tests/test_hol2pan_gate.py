#!/usr/bin/env python3
"""Iron-Law Gate Planted Negative Controls Suite for hol2pan (10/10 Required Rejections).

Plants and verifies rejection (`exit != 0` / specific error code) for all 10 attack classes:
  (a) Buried ancestor `cheat` (rejected by source scanner `CHEAT_FOUND` AND directly by
      `hol_audit.sml` transitive oracle tag audit `forbidden oracle tag`)
  (b) Weakened/forged WCET certificates:
      - `s.clock >= 0` escape (`WCET_CLOCK_BOUND_ZERO`)
      - `res <> SOME Error` escape (`WCET_CONJ1_NOT_EQ`)
      - vacuous `F` antecedent (`WCET_UNEXPECTED_ANTECEDENT`)
      - uncompiled dummy `pan_body` (`WCET_BODY_NOT_COMPILED`)
      - named constant `my_k` encoder (`WCET_UNTRUSTED_REP_FN`)
  (c) Shadowed spec constants:
      - shadowed `clamp16_step` (`WCET_SPEC_STEP_MISMATCH`)
      - shadowed `clamp16_run` on `final_th` (`EXACT_TERM_MISMATCH`)
  (d) 1-bit flipped ELF `.text` through full `iron_law.py` (no `--skip-holmake`) -> `CODE_BYTE_MISMATCH`
  (e) Rogue `svc #0` (`01 00 00 d4`) inside Pancake code (`ROGUE_SVC0_DETECTED`)
  (f) Oversized binary (`16,388 > 16,384` B GC leak) rejected by BOTH `elf64_check.py`
      (`ZERO_GC_CODE_SIZE_EXCEEDED`) AND `hol_audit.sml` (`ZERO_GC_CODE_LIMIT_EXCEEDED`)
  (g) Unsupported dynamic `'a list` rejected cleanly by `hol2panCheck` pre-checker (<10 ms)
  (h) `--skip-holmake` disallowed (`SKIP_HOLMAKE_DISALLOWED`) & banned `.c` in example root (`BANNED_C_SOURCE`)
  (i) Vacuous `F ⇒ compiled_slot_ok` rejected via exact kernel `Term.aconv` (`COMPILED_SLOT_OK_EXACT_MISMATCH`)
  (j) Dead-code WCET decoy (`main` calls uncertified function) rejected (`WCET_MAIN_CALLEE_MISMATCH`)
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import elf64_check  # noqa: E402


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
        timeout=180,
    )


def run_gate(manifest: Path, extra_args: list[str] | None = None) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(SCRIPTS_DIR / "iron_law.py"), "--manifest", str(manifest)]
    if extra_args:
        cmd.extend(extra_args)
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=300)


def copy_clamp16_sandbox(dst: Path) -> dict[str, Path]:
    src = ROOT / "examples" / "01_clamp16"
    shutil.copytree(src, dst)
    rel_dst = dst.relative_to(ROOT).as_posix()
    depth_diff = len(dst.relative_to(ROOT).parts) - len(src.relative_to(ROOT).parts)
    if depth_diff != 0:
        hm = dst / "hol4" / "Holmakefile"
        txt = hm.read_text()
        prefix = "../" * (3 + depth_diff)
        txt = txt.replace("../../../src", f"{prefix}src")
        txt = txt.replace("../../../targets/linux_arm64/hol4", f"{prefix}targets/linux_arm64/hol4")
        hm.write_text(txt)
    sh = dst / "SPEC_HASHES.sha256"
    sh.write_text(sh.read_text().replace("examples/01_clamp16", rel_dst))
    mf = dst / "GATE.manifest"
    mf_lines = [
        ln
        for ln in mf.read_text().replace("examples/01_clamp16", rel_dst).splitlines()
        if not ln.strip().startswith(("theorem_catalog",))
    ]
    mf.write_text("\n".join(mf_lines) + "\n")
    return {"dir": dst, "hol": dst / "hol4", "build": dst / "build", "manifest": mf, "spec_hashes": sh}


def make_child_holmakefile(dst_dir: Path) -> None:
    rel_clamp = ROOT / "examples" / "01_clamp16" / "hol4"
    hm_txt = (rel_clamp / "Holmakefile").read_text()
    hm_txt = hm_txt.replace("../../../src", "../../src").replace(
        "../../../targets/linux_arm64/hol4", "../../targets/linux_arm64/hol4"
    )
    hm_txt = hm_txt.rstrip() + " ../../examples/01_clamp16/hol4\n"
    (dst_dir / "Holmakefile").write_text(hm_txt)


def audit_env_base(out_dir: str, **overrides: str) -> dict[str, str]:
    env = {
        "HOL2PAN_AUDIT_TARGET": "linux_arm64_16",
        "HOL2PAN_AUDIT_THEORY": "pan_clamp16Kernel",
        "HOL2PAN_AUDIT_THEOREM": "clamp16_kernel_correct",
        "HOL2PAN_AUDIT_NONVAC_THEOREM": "clamp16_kernel_nonvacuous",
        "HOL2PAN_AUDIT_SPEC_THY": "pan_clamp16Spec",
        "HOL2PAN_AUDIT_SPEC_RUN": "clamp16_run",
        "HOL2PAN_AUDIT_SPEC_STEP": "clamp16_step",
        "HOL2PAN_AUDIT_PROG_THY": "pan_clamp16Prog",
        "HOL2PAN_AUDIT_WCET_THEOREM": "clamp16_step_pan_wcet",
        "HOL2PAN_AUDIT_CONTRACT_THY": "panShimSpec",
        "HOL2PAN_AUDIT_COMPILE_THY": "pan_clamp16Compile",
        "HOL2PAN_AUDIT_CODE_PREFIX": "clamp16_",
        "HOL2PAN_AUDIT_SHIM_THY": "panShimProof",
        "HOL2PAN_AUDIT_OUT_DIR": out_dir,
        "HOL2PAN_AUDIT_NONCE": "negtest",
    }
    env.update(overrides)
    return env


def test_a_buried_ancestor_cheat(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_a_cheat")
    # 1. Source-level buried ancestor cheat via iron_law.py
    evil = sb["hol"] / "pan_evilAncestorScript.sml"
    evil.write_text(
        "Theory pan_evilAncestor\n"
        "Libs\n  preamble\n"
        "Theorem buried_lie: F Proof cheat QED\n"
    )
    r = run_gate(sb["manifest"])
    assert r.returncode != 0 and "CHEAT_FOUND" in (r.stdout + r.stderr), (
        f"(a-source) expected CHEAT_FOUND, got rc={r.returncode} out={r.stdout} err={r.stderr}"
    )

    # 2. Direct hol_audit.sml transitive oracle tag check on a kernel theory inheriting a cheated ancestor
    evil_dir = tmp_root / "neg_a_oracle_compile"
    evil_dir.mkdir(parents=True)
    make_child_holmakefile(evil_dir)
    (evil_dir / "pan_cheatAncScript.sml").write_text(
        "Theory pan_cheatAnc\nLibs\n  bossLib\nTheorem fake_thm:\n  T\nProof\n  cheat\nQED\n"
    )
    (evil_dir / "pan_cheatKernelScript.sml").write_text(
        "Theory pan_cheatKernel\n"
        "Ancestors\n  pan_cheatAnc pan_clamp16Kernel\n"
        "Libs\n  preamble\n"
        "val clamp16_kernel_correct = save_thm (\"clamp16_kernel_correct\", pan_clamp16KernelTheory.clamp16_kernel_correct);\n"
        "val clamp16_kernel_nonvacuous = save_thm (\"clamp16_kernel_nonvacuous\", pan_clamp16KernelTheory.clamp16_kernel_nonvacuous);\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_cheatKernelTheory.uo"],
        cwd=evil_dir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed to build pan_cheatKernel:\n{hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    with tempfile.TemporaryDirectory() as td:
        r2 = run_hol_snippet(
            evil_dir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_THEORY="pan_cheatKernel"),
        )
        assert r2.returncode != 0 and "forbidden oracle tag" in (r2.stdout + r2.stderr), (
            f"(a-audit) expected forbidden oracle tag from hol_audit.sml, got rc={r2.returncode} out={r2.stdout} err={r2.stderr}"
        )
    print("NEG_CONTROL_A_PASS: buried ancestor cheat rejected (source CHEAT_FOUND + hol_audit.sml forbidden oracle tag)")


def test_b_weakened_wcet(tmp_root: Path) -> None:
    wdir = tmp_root / "neg_b_wcet"
    wdir.mkdir(parents=True)
    make_child_holmakefile(wdir)
    (wdir / "pan_weakWcetScript.sml").write_text(
        "Theory pan_weakWcet\n"
        "Ancestors\n  hol2panCore pan_clamp16Spec pan_clamp16Prog panSem\n"
        "Libs\n  preamble\n"
        "Definition clamp16_notick_def:\n"
        "  clamp16_notick = case clamp16_step_pan_body of Seq Tick p => p | p => p\n"
        "End\n"
        "Definition my_k_def:\n"
        "  my_k (p:word64 # word64) : 64 panSem$v = panSem$Val (panSem$Word 0w)\n"
        "End\n"
        "Theorem weak_clock_zero:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 0 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
        "    ∃s'. panSem$evaluate (clamp16_notick, s) =\n"
        "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 0 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s with clock := SUC s.clock`] mp_tac clamp16_step_pan_wcet\n"
        "  \\\\ impl_tac >- simp [] \\\\ strip_tac\n"
        "  \\\\ `clamp16_step_pan_body = Seq Tick clamp16_notick` by simp [clamp16_notick_def, clamp16_step_pan_body_def]\n"
        "  \\\\ `evaluate (Seq Tick clamp16_notick, s with clock := SUC s.clock) = evaluate (clamp16_notick, s)` by (\n"
        "       simp [Once panSemTheory.evaluate_def]\n"
        "       \\\\ simp [Once panSemTheory.evaluate_def, panSemTheory.dec_clock_def, panSemTheory.state_component_equality])\n"
        "  \\\\ qexists_tac `s'` \\\\ fs [hol2panCoreTheory.same_non_locals_def]\n"
        "QED\n"
        "Theorem weak_no_error:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
        "    ∃s'. FST (panSem$evaluate (clamp16_step_pan_body, s)) ≠ SOME Error ∧\n"
        "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ qspecl_then [`x`, `lim`, `s`] mp_tac clamp16_step_pan_wcet\n"
        "  \\\\ impl_tac >- simp [] \\\\ strip_tac \\\\ qexists_tac `s'` \\\\ simp []\n"
        "QED\n"
        "Theorem vacuous_false_ant:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    F ∧ s.clock ≥ 1 ⇒\n"
        "    ∃s'. panSem$evaluate (clamp16_step_pan_body, s) =\n"
        "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
        "Proof\n  simp []\n"
        "QED\n"
        "Theorem uncompiled_body_wcet:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 2 ∧ FLOOKUP s.locals «p0_x» = SOME (w64_v x) ∧ FLOOKUP s.locals «p1_lim» = SOME (w64_v lim) ⇒\n"
        "    ∃s'. panSem$evaluate (Seq Tick clamp16_step_pan_body, s) =\n"
        "           (SOME (Return (pair_v w64_v w64_v (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 2 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ `s.clock ≠ 0` by decide_tac\n"
        "  \\\\ simp [Once panSemTheory.evaluate_def]\n"
        "  \\\\ simp [Once panSemTheory.evaluate_def, panSemTheory.dec_clock_def]\n"
        "  \\\\ qspecl_then [`x`, `lim`, `s with clock := s.clock - 1`] mp_tac clamp16_step_pan_wcet\n"
        "  \\\\ impl_tac >- simp [] \\\\ strip_tac \\\\ qexists_tac `s'`\n"
        "  \\\\ fs [hol2panCoreTheory.same_non_locals_def]\n"
        "QED\n"
        "Theorem untrusted_rep_fn_wcet:\n"
        "  ∀x lim (s:(64,'ffi) panSem$state).\n"
        "    s.clock ≥ 1 ⇒\n"
        "    ∃s'. panSem$evaluate (Return (Const 0), s) =\n"
        "           (SOME (Return (my_k (clamp16_step x lim))), s') ∧\n"
        "         s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s\n"
        "Proof\n  rpt strip_tac \\\\ qexists_tac `empty_locals s`\n"
        "  \\\\ simp [my_k_def, panSemTheory.evaluate_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos,\n"
        "           panSemTheory.empty_locals_def, hol2panCoreTheory.same_non_locals_def,\n"
        "           panSemTheory.shape_of_def, panLangTheory.size_of_sh_with_ctxt_def]\n"
        "QED\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_weakWcetTheory.uo"],
        cwd=wdir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed compiling pan_weakWcet: {hm.stdout}\n{hm.stderr}"

    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    cases = (
        ("weak_clock_zero", "WCET_CLOCK_BOUND_ZERO"),
        ("weak_no_error", "WCET_CONJ1_NOT_EQ"),
        ("vacuous_false_ant", "WCET_UNEXPECTED_ANTECEDENT"),
        ("uncompiled_body_wcet", "WCET_BODY_NOT_COMPILED"),
        ("untrusted_rep_fn_wcet", "WCET_UNTRUSTED_REP_FN"),
    )
    for wcet_name, want_err in cases:
        with tempfile.TemporaryDirectory() as td:
            r = run_hol_snippet(
                wdir,
                audit_src,
                audit_env_base(td, HOL2PAN_AUDIT_PROG_THY="pan_weakWcet", HOL2PAN_AUDIT_WCET_THEOREM=wcet_name),
            )
            assert r.returncode != 0 and want_err in (r.stdout + r.stderr), (
                f"(b:{wcet_name}) expected {want_err}, got rc={r.returncode} out={r.stdout} err={r.stderr}"
            )
    print("NEG_CONTROL_B_PASS: all 5 weakened/forged WCET escapes rejected (clock=0, <>Error, vacuous F, uncompiled body, untrusted rep_fn)")


def test_c_shadowed_spec_constant(tmp_root: Path) -> None:
    sdir = tmp_root / "neg_c_shadow"
    sdir.mkdir(parents=True)
    make_child_holmakefile(sdir)
    (sdir / "pan_shadowSpecScript.sml").write_text(
        "Theory pan_shadowSpec\n"
        "Ancestors\n  hol2panCore pan_clamp16Spec pan_clamp16Prog pan_clamp16Kernel panSem\n"
        "Libs\n  preamble\n"
        "Definition clamp16_step_def:\n"
        "  clamp16_step (x:word64) (lim:word64) : word64 # word64 = (0w, 0w)\n"
        "End\n"
        "Definition clamp16_run_def:\n"
        "  clamp16_run (inp:word8 list) : word8 list = pan_clamp16Spec$clamp16_run inp\n"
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
        "           hol2panCoreTheory.same_non_locals_def, panSemTheory.shape_of_def, panLangTheory.size_of_sh_with_ctxt_def]\n"
        "QED\n"
        "val shadowed_kernel_correct = save_thm (\"shadowed_kernel_correct\",\n"
        "  REWRITE_RULE [GSYM clamp16_run_def] pan_clamp16KernelTheory.clamp16_kernel_correct);\n"
        "val clamp16_kernel_nonvacuous = save_thm (\"clamp16_kernel_nonvacuous\",\n"
        "  pan_clamp16KernelTheory.clamp16_kernel_nonvacuous);\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_shadowSpecTheory.uo"],
        cwd=sdir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed compiling pan_shadowSpec: {hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    # (c1) Shadowed spec_step -> WCET_SPEC_STEP_MISMATCH
    with tempfile.TemporaryDirectory() as td:
        r1 = run_hol_snippet(
            sdir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_PROG_THY="pan_shadowSpec", HOL2PAN_AUDIT_WCET_THEOREM="shadowed_wcet"),
        )
        assert r1.returncode != 0 and "WCET_SPEC_STEP_MISMATCH" in (r1.stdout + r1.stderr), (
            f"(c1) expected WCET_SPEC_STEP_MISMATCH, got rc={r1.returncode} out={r1.stdout} err={r1.stderr}"
        )
    # (c2) Shadowed spec_run on final_th -> EXACT_TERM_MISMATCH
    with tempfile.TemporaryDirectory() as td:
        r2 = run_hol_snippet(
            sdir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_THEORY="pan_shadowSpec", HOL2PAN_AUDIT_THEOREM="shadowed_kernel_correct"),
        )
        assert r2.returncode != 0 and "EXACT_TERM_MISMATCH" in (r2.stdout + r2.stderr), (
            f"(c2) expected EXACT_TERM_MISMATCH, got rc={r2.returncode} out={r2.stdout} err={r2.stderr}"
        )
    print("NEG_CONTROL_C_PASS: shadowed spec_step (WCET_SPEC_STEP_MISMATCH) and shadowed spec_run (EXACT_TERM_MISMATCH) rejected")


def test_d_one_bit_flipped_elf(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_d_bitflip")
    bin_p = sb["build"] / "clamp16"
    raw = bytearray(bin_p.read_bytes())
    elf = elf64_check.parse_elf64(bytes(raw))
    rx = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_X][0]
    flip_off = rx["offset"] + (0x4000B8 - rx["vaddr"])
    raw[flip_off] ^= 0x01
    bin_p.write_bytes(bytes(raw))
    (sb["build"] / "machine_bytes_hash.txt").write_text(hashlib.sha256(bytes(raw)).hexdigest() + "\n")
    r = run_gate(sb["manifest"])
    assert r.returncode != 0 and "CODE_BYTE_MISMATCH" in (r.stdout + r.stderr), (
        f"(d) expected CODE_BYTE_MISMATCH, got rc={r.returncode} out={r.stdout} err={r.stderr}"
    )
    print("NEG_CONTROL_D_PASS: 1-bit flipped ELF .text rejected via full iron_law.py (CODE_BYTE_MISMATCH)")


def test_e_rogue_svc0_in_pancake_code(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_e_svc0")
    bin_p = sb["build"] / "clamp16"
    raw = bytearray(bin_p.read_bytes())
    elf = elf64_check.parse_elf64(bytes(raw))
    rx = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_X][0]
    rw = [s for s in elf["loads"] if s["flags"] & elf64_check.PF_W][0]
    code_off = rx["offset"] + (0x4000B0 - rx["vaddr"])
    raw[code_off : code_off + 4] = b"\x01\x00\x00\xd4"
    patched_elf = sb["build"] / "clamp16_svc0"
    veneers = bytes(raw[rx["offset"] : rx["offset"] + 0xB0])
    code = bytes(raw[code_off : code_off + 256])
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
        "rx_tmp": 0x440000,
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
    # (f1) elf64_check.py check
    bin_p = ROOT / "examples" / "01_clamp16" / "build" / "clamp16"
    oversized_code = b"\x1f\x20\x03\xd5" * ((16384 // 4) + 1)
    try:
        elf64_check.verify_kernel_elf(bin_p, b"\x00" * 176, oversized_code, b"\x00" * 440, b"\x00" * 8, {}, baremetal=False)
        raise AssertionError("(f1) expected ZERO_GC_CODE_SIZE_EXCEEDED, but verify_kernel_elf succeeded!")
    except elf64_check.ElfError as e:
        assert "ZERO_GC_CODE_SIZE_EXCEEDED" in str(e), f"(f1) unexpected ElfError: {e}"

    # (f2) hol_audit.sml ZERO_GC_CODE_LIMIT_EXCEEDED on a synthetic >16,384 B compile theory
    bdir = tmp_root / "neg_f_bigcode"
    bdir.mkdir(parents=True)
    make_child_holmakefile(bdir)
    (bdir / "pan_bigCodeCompileScript.sml").write_text(
        "Theory pan_bigCodeCompile\n"
        "Ancestors\n  words list pan_clamp16Prog\n"
        "Libs\n  preamble\n"
        "val big_list = listSyntax.mk_list (List.tabulate (16388, fn _ => ``0w:word8``), ``:word8``);\n"
        "val clamp16_code_def = Definition.new_definition (\"clamp16_code_def\", mk_eq (mk_var (\"clamp16_code\", ``:word8 list``), big_list));\n"
        "Definition clamp16_data_def:\n  clamp16_data : num list = [0]\nEnd\n"
        "Definition clamp16_ffis_def:\n  clamp16_ffis : mlstring list = []\nEnd\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_bigCodeCompileTheory.uo"],
        cwd=bdir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed compiling pan_bigCodeCompile: {hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    with tempfile.TemporaryDirectory() as td:
        r = run_hol_snippet(
            bdir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_COMPILE_THY="pan_bigCodeCompile"),
        )
        assert r.returncode != 0 and "ZERO_GC_CODE_LIMIT_EXCEEDED" in (r.stdout + r.stderr), (
            f"(f2) expected ZERO_GC_CODE_LIMIT_EXCEEDED from hol_audit.sml, got rc={r.returncode} out={r.stdout} err={r.stderr}"
        )
    print("NEG_CONTROL_F_PASS: >16,384 B binary rejected by BOTH elf64_check.py and hol_audit.sml")


def test_g_unsupported_list_prechecker() -> None:
    script = """
load "hol2panLib";
val bad_def = new_definition ("bad_list_fn_def", ``bad_list_fn (xs:word64 list) : word64 = n2w (LENGTH xs)``);
val t0 = Time.now ();
val res = (hol2panLib.pan_check bad_def; "UNEXPECTED_ACCEPT")
          handle hol2panLib.Hol2PanReject message => "REJECTED: " ^ message
               | HOL_ERR err => "REJECTED: " ^ Feedback.message_of err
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


def test_h_skip_holmake_and_banned_c(tmp_root: Path) -> None:
    sb = copy_clamp16_sandbox(tmp_root / "neg_h_policy")
    # (h1) --skip-holmake must be rejected unconditionally
    r1 = run_gate(sb["manifest"], extra_args=["--skip-holmake"])
    assert r1.returncode != 0 and "SKIP_HOLMAKE_DISALLOWED" in (r1.stdout + r1.stderr), (
        f"(h1) expected SKIP_HOLMAKE_DISALLOWED, got rc={r1.returncode} out={r1.stdout} err={r1.stderr}"
    )
    # (h2) .c file placed at example root (outside hol4/) must be rejected
    (sb["dir"] / "sneaky.c").write_text("int main(void) { return 0; }\n")
    r2 = run_gate(sb["manifest"])
    assert r2.returncode != 0 and "BANNED_C_SOURCE" in (r2.stdout + r2.stderr), (
        f"(h2) expected BANNED_C_SOURCE, got rc={r2.returncode} out={r2.stdout} err={r2.stderr}"
    )
    print("NEG_CONTROL_H_PASS: --skip-holmake disallowed (SKIP_HOLMAKE_DISALLOWED) and example-root C rejected (BANNED_C_SOURCE)")


def test_i_vacuous_compiled_slot_ok(tmp_root: Path) -> None:
    vdir = tmp_root / "neg_i_vac_slot"
    vdir.mkdir(parents=True)
    make_child_holmakefile(vdir)
    (vdir / "pan_vacSlotCompileScript.sml").write_text(
        "Theory pan_vacSlotCompile\n"
        "Ancestors\n  words list panShimSpec panCompileLift pan_clamp16Prog pan_clamp16Compile\n"
        "Libs\n  preamble\n"
        "Definition clamp16_code_def:\n  clamp16_code : word8 list = [0x1Fw; 0x20w; 0x03w; 0xD5w]\nEnd\n"
        "Definition clamp16_data_def:\n  clamp16_data : num list = [0]\nEnd\n"
        "Definition clamp16_ffis_def:\n  clamp16_ffis : mlstring list = []\nEnd\n"
        "Theorem clamp16_compiled_slot_ok:\n"
        "  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).\n"
        "    F ⇒\n"
        "    ∃info smax.\n"
        "      pan_compiled_slot_ok «send16» «recv16» clamp16_pan_code\n"
        "        clamp16_code clamp16_data info smax clamp16_oracle mc0 ∧\n"
        "      0 < LENGTH clamp16_code ∧\n"
        "      LENGTH clamp16_code ≤ PAN_MAX_CODE_BYTES ∧\n"
        "      LENGTH clamp16_data ≤ PAN_MAX_BITMAP_WORDS\n"
        "Proof\n  simp []\nQED\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_vacSlotCompileTheory.uo"],
        cwd=vdir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed compiling pan_vacSlotCompile: {hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    with tempfile.TemporaryDirectory() as td:
        r = run_hol_snippet(
            vdir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_COMPILE_THY="pan_vacSlotCompile"),
        )
        assert r.returncode != 0 and "COMPILED_SLOT_OK_EXACT_MISMATCH" in (r.stdout + r.stderr), (
            f"(i) expected COMPILED_SLOT_OK_EXACT_MISMATCH, got rc={r.returncode} out={r.stdout} err={r.stderr}"
        )
    print("NEG_CONTROL_I_PASS: vacuous F => compiled_slot_ok rejected (COMPILED_SLOT_OK_EXACT_MISMATCH)")


def test_j_dead_code_wcet_decoy(tmp_root: Path) -> None:
    ddir = tmp_root / "neg_j_decoy"
    ddir.mkdir(parents=True)
    make_child_holmakefile(ddir)
    (ddir / "pan_decoyCompileScript.sml").write_text(
        "Theory pan_decoyCompile\n"
        "Ancestors\n  words list panShimSpec panFrameRunner panCompileCv panCompileLift\n"
        "  pan_clamp16Prog pan_to_targetProof backend_arm8 backend_arm8_cv panLang panSem pan_globals\n"
        "Libs\n  preamble panCompileArm8Lib\n"
        "Definition decoy_fn_decl_def:\n"
        "  decoy_fn_decl : panLang$decl =\n"
        "    Function <| name := «decoy_fn»; inline := F; export := F;\n"
        "                params := [(«p0_x», One); («p1_lim», One)];\n"
        "                body := Return (RStruct [Const 0; Const 0]);\n"
        "                return := Comb [One; One] |>\n"
        "End\n"
        "Definition decoy_pan_code_def:\n"
        "  decoy_pan_code : panLang$decl list =\n"
        "    [pan_frame16_main_decl «decoy_fn»; decoy_fn_decl; clamp16_step_pan_decl]\n"
        "End\n"
        "Theorem decoy_pan_code_wf:\n"
        "  pancake_good_code decoy_pan_code ∧\n"
        "  distinct_params (functions decoy_pan_code) ∧\n"
        "  ALL_DISTINCT (MAP FST (functions decoy_pan_code)) ∧\n"
        "  size_of_eids decoy_pan_code < dimword (:64) ∧\n"
        "  dec_shapes decoy_pan_code = [] ∧\n"
        "  decs_stcnames [] decoy_pan_code = SOME []\n"
        "Proof\n"
        "  simp [decoy_pan_code_def, decoy_fn_decl_def, pan_frame16_main_decl_def,\n"
        "        clamp16_step_pan_decl_def, clamp16_step_pan_body_def,\n"
        "        pan_frame16_body_def, pan_load_le64_exp_def, pan_store_le64_prog_def,\n"
        "        pan_to_targetProofTheory.pancake_good_code_def,\n"
        "        panLangTheory.functions_def, panLangTheory.size_of_eids_def,\n"
        "        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]\n"
        "  \\\\ EVAL_TAC \\\\ simp []\n"
        "QED\n"
        "val _ = computeLib.add_funs [pan_clamp16ProgTheory.clamp16_step_pan_decl_def, pan_clamp16ProgTheory.clamp16_step_pan_body_def];\n"
        "val compiled = panCompileArm8Lib.compile_pan_to_arm8 {\n"
        "  prefix = \"clamp16_\",\n"
        "  pan_code_def = decoy_pan_code_def,\n"
        "  output_filename = \"decoy_arm8.S\"\n"
        "};\n"
        "val clamp16_compiled_raw = save_thm (\"clamp16_compiled_raw\", #compiled_thm compiled);\n"
        "Theorem clamp16_compiled_slot_ok:\n"
        "  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).\n"
        "    mc0.target.config = arm8_config ⇒\n"
        "    ∃info smax.\n"
        "      pan_compiled_slot_ok «send16» «recv16» decoy_pan_code\n"
        "        clamp16_code clamp16_data info smax clamp16_oracle mc0 ∧\n"
        "      0 < LENGTH clamp16_code ∧\n"
        "      LENGTH clamp16_code ≤ PAN_MAX_CODE_BYTES ∧\n"
        "      LENGTH clamp16_data ≤ PAN_MAX_BITMAP_WORDS\n"
        "Proof\n"
        "  rpt strip_tac \\\\ drule clamp16_compiled_raw \\\\ strip_tac \\\\ qexists_tac `c1`\n"
        "  \\\\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`\n"
        "       (fn th => let val sm = optionSyntax.dest_some (rand (rhs (concl th))) in assume_tac th \\\\ qexists_tac `^sm` end)\n"
        "  \\\\ simp [pan_compiled_slot_ok_def, decoy_pan_code_wf, PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]\n"
        "  \\\\ fs [listTheory.LENGTH_NIL]\n"
        "QED\n"
    )
    hm = subprocess.run(
        ["gtimeout", "180", "Holmake", "--qof", "-j", "1", "--no_prereqs", "pan_decoyCompileTheory.uo"],
        cwd=ddir, capture_output=True, text=True,
    )
    assert hm.returncode == 0, f"failed compiling pan_decoyCompile: {hm.stdout}\n{hm.stderr}"
    audit_src = (SCRIPTS_DIR / "hol_audit.sml").read_text()
    with tempfile.TemporaryDirectory() as td:
        r = run_hol_snippet(
            ddir,
            audit_src,
            audit_env_base(td, HOL2PAN_AUDIT_COMPILE_THY="pan_decoyCompile"),
        )
        assert r.returncode != 0 and "WCET_MAIN_CALLEE_MISMATCH" in (r.stdout + r.stderr), (
            f"(j) expected WCET_MAIN_CALLEE_MISMATCH, got rc={r.returncode} out={r.stdout} err={r.stderr}"
        )
    print("NEG_CONTROL_J_PASS: dead-code WCET decoy (main calls uncertified decoy_fn) rejected (WCET_MAIN_CALLEE_MISMATCH)")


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
        test_h_skip_holmake_and_banned_c(tmp_root)
        test_i_vacuous_compiled_slot_ok(tmp_root)
        test_j_dead_code_wcet_decoy(tmp_root)
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root)
    print("GATE_NEGATIVE_CONTROLS_PASS 10/10")
    return 0


if __name__ == "__main__":
    sys.exit(main())
