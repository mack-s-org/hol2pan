#!/usr/bin/env python3
"""hol2pan v2 — One-Command Certifying Zero-GC HOL4 -> Pancake -> ARM64 Build Pipeline.

Usage:
  python3 scripts/hol2pan_build.py \\
    --spec <SpecScript.sml> \\
    --fn <hol_fn_name> \\
    --target linux_arm64|baremetal_arm64 \\
    --out <dir>

Automatically executes:
  1. hol2panTransLib.translate_kernel_module (HOL4 -> Pancake AST + *_pan_wcet + *_pan_semantics)
  2. panCompileArm8Lib.compile_pan_to_arm8 (in-logic cv_trans ARM64 compilation)
  3. panCompose (Linux ARM64 ELF) OR panBaremetalCompose (zero-OS EL1h bare-metal image)
  4. Static ARM64 ELF linking (zero libc, zero GC, gap_bytes=0)
  5. scripts/iron_law.py (exact Term.aconv, gap_bytes=0, 0 svc #0 on bare-metal,
     4 bool axioms, SPEC_HASHES.sha256).
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def die(msg: str) -> None:
    print(f"hol2pan_build: ERROR: {msg}", file=sys.stderr)
    sys.exit(1)


def check_toolchain_env() -> tuple[Path, Path]:
    holdir = os.environ.get("HOLDIR", "").strip()
    cakemldir = os.environ.get("CAKEMLDIR", "").strip()
    if not holdir:
        die("HOLDIR is not set; export HOLDIR=/path/to/HOL before running hol2pan_build.py")
    if not cakemldir:
        die("CAKEMLDIR is not set; export CAKEMLDIR=/path/to/cakeml before running hol2pan_build.py")
    hp = Path(holdir).resolve()
    cp = Path(cakemldir).resolve()
    if not (hp / "bin" / "Holmake").is_file():
        die(f"HOLDIR does not contain bin/Holmake: {hp}")
    if not (cp / "pancake").is_dir():
        die(f"CAKEMLDIR does not contain pancake/: {cp}")
    return hp, cp


def parse_spec_metadata(spec_path: Path, fn_name: str) -> dict[str, object]:
    txt = spec_path.read_text(errors="replace")
    m_thy = re.search(r"^\s*Theory\s+([A-Za-z0-9_]+)\b", txt, re.MULTILINE)
    if not m_thy:
        die(f"could not find `Theory <name>` header in {spec_path}")
    spec_thy = m_thy.group(1)

    defs = re.findall(r"^\s*Definition\s+([A-Za-z0-9_]+)_def\s*:", txt, re.MULTILINE)
    if fn_name not in defs:
        die(f"function `{fn_name}_def` not found in {spec_path} (found: {', '.join(defs)})")

    stem = fn_name[:-5] if fn_name.endswith("_step") else fn_name
    init_name = f"{stem}_init" if f"{stem}_init" in defs else ""
    run_name = f"{stem}_run" if f"{stem}_run" in defs else ""
    return {
        "spec_thy": spec_thy,
        "defs": defs,
        "stem": stem,
        "init_name": init_name,
        "run_name": run_name,
    }


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel_from(base: Path, target: Path) -> str:
    return os.path.relpath(target.resolve(), base.resolve()).replace("\\", "/")


def write_text(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content)


def build_holmakefile(hol_dir: Path, include_baremetal: bool, extra_inc: list[Path]) -> str:
    incs = [
        "$(CAKEMLDIR)/pancake",
        "$(CAKEMLDIR)/pancake/semantics",
        "$(CAKEMLDIR)/pancake/proofs",
        "$(CAKEMLDIR)/compiler/backend",
        "$(CAKEMLDIR)/compiler/backend/arm8",
        "$(CAKEMLDIR)/compiler/backend/arm8/proofs",
        "$(CAKEMLDIR)/compiler/backend/cv_compute",
        "$(CAKEMLDIR)/compiler/backend/proofs",
        "$(CAKEMLDIR)/compiler/backend/semantics",
        "$(CAKEMLDIR)/compiler/encoders/arm8",
        "$(CAKEMLDIR)/compiler/encoders/arm8/proofs",
        "$(CAKEMLDIR)/compiler/encoders/asm",
        "$(CAKEMLDIR)/cv_translator",
        "$(CAKEMLDIR)/misc",
        "$(CAKEMLDIR)/semantics/ffi",
        rel_from(hol_dir, REPO_ROOT / "src"),
        rel_from(hol_dir, REPO_ROOT / "compiler"),
        rel_from(hol_dir, REPO_ROOT / "targets" / "linux_arm64" / "hol4"),
    ]
    if include_baremetal:
        incs.append(rel_from(hol_dir, REPO_ROOT / "targets" / "baremetal_arm64" / "hol4"))
    for p in extra_inc:
        r = rel_from(hol_dir, p)
        if r not in incs:
            incs.append(r)
    inc_str = " \\\n  ".join(incs)
    return (
        f"INCLUDES = {inc_str}\n"
        "HOLHEAP = $(CAKEMLDIR)/cv_translator/cake_compile_heap\n"
    )


def gen_prog_script(
    prog_thy: str,
    spec_thy: str,
    prefix: str,
    fn_name: str,
    init_name: str,
    helpers: list[str],
    tailrecs: list[tuple[str, int]],
    baremetal: bool,
) -> str:
    ancs = [
        "hol2panCore", "hol2panLoop", "hol2panV2Core", "hol2panArena",
        "panShimSpec", "panFrameSpec", "panFrameRunner", "panFrame16Runner", "panFrame64Runner",
        "panSlotUtil", "panCompileLift", "panLang", "panSem", spec_thy,
    ]
    if baremetal:
        ancs.extend(["panBaremetalSpec", "panBaremetalCompose"])
    helpers_sml = "[\n    " + ",\n    ".join(f"{spec_thy}Theory.{h}_def" for h in helpers) + "\n  ]" if helpers else "[]"
    tailrecs_sml = (
        "[\n    "
        + ",\n    ".join(f"({spec_thy}Theory.{nm}_def, {fuel})" for nm, fuel in tailrecs)
        + "\n  ]"
        if tailrecs
        else "[]"
    )
    bm_sml = "true" if baremetal else "false"
    return f"""(*
  {prog_thy}: Auto-Generated Certifying hol2pan v2 Translation Module.
  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory {prog_thy}
Ancestors
  {" ".join(ancs)}
Libs
  preamble hol2panTransLib

val _ =
  hol2panTransLib.translate_kernel_module {{
    prefix    = "{prefix}",
    helpers   = {helpers_sml},
    tailrecs  = {tailrecs_sml},
    step_def  = {spec_thy}Theory.{fn_name}_def,
    init_def  = {spec_thy}Theory.{init_name}_def,
    baremetal = {bm_sml}
  }};
"""


def gen_compile_script(
    compile_thy: str,
    spec_thy: str,
    prog_thy: str,
    prefix: str,
    asm_rel: str,
) -> str:
    return f"""(*
  {compile_thy}: Auto-Generated In-Logic Zero-GC ARM64 Compilation via cv_trans.
*)
Theory {compile_thy}
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  {spec_thy} {prog_thy}
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {{
    prefix          = "{prefix}",
    pan_code_def    = {prog_thy}Theory.{prefix}pan_code_def,
    output_filename = "{asm_rel}"
  }};

val {prefix}compiled_raw = save_thm ("{prefix}compiled_raw", #compiled_thm compiled);

Theorem {prefix}compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» {prefix}pan_code
        {prefix}code {prefix}data info smax {prefix}oracle mc0 ∧
      0 < LENGTH {prefix}code ∧
      LENGTH {prefix}code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH {prefix}data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\\\ drule {prefix}compiled_raw
  \\\\ strip_tac
  \\\\ qexists_tac `c1`
  \\\\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\\\ qexists_tac `^sm` end)
  \\\\ simp [pan_compiled_slot_ok_def, {prefix}pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\\\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\\\ simp []
QED
"""


def gen_linux_kernel_script(
    kernel_thy: str,
    spec_thy: str,
    prog_thy: str,
    compile_thy: str,
    prefix: str,
    fn_name: str,
    init_name: str,
    run_name: str,
) -> str:
    return f"""(*
  {kernel_thy}: Auto-Generated Whole-Binary ARM64 Linux Theorem & Non-Vacuity Certificate.
*)
Theory {kernel_thy}
Ancestors
  panShimSpec panFrameSpec panArm8Erasure panShimProof panSlotUtil
  panCompileLift panCompose
  {spec_thy} {prog_thy} {compile_thy}
Libs
  preamble

Theorem {prefix}kernel_correct:
  ∀ms0:arm8_state.
    pan_slot_loaded pan_shim64_words {prefix}code {prefix}data ms0 ⇒
      let ms1 = FUNPOW arm8$Next 43 ms0 in
      let cb_end = slot_cb_end (LENGTH {prefix}code) in
      let bm_end = slot_bm_buf_end (LENGTH {prefix}data) in
      let cbsp = slot_cbspace (LENGTH {prefix}code) in
      (∀(io:frame_io) ffi_if inst_if.
         io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ∧
         real_interfer_ok_slot cb_end bm_end cbsp
           [ExtCall «send64»; ExtCall «recv64»] (bits_of ms0) ffi_if inst_if ⇒
           let rmc = real_mc (bits_of ms0)
                       (pan_mc_slot cb_end bm_end
                          [ExtCall «send64»; ExtCall «recv64»] ffi_if inst_if) in
             rmc.target = arm8_target_real (bits_of ms0) ∧
             ¬machine_sem rmc (frame64_ffi io) ms1 Fail) ∧
      (∀inp:word8 list.
         ∃inp_f out_f ms_f.
           RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
             (inp, [], ms0) (inp_f, out_f, ms_f) ∧
           svc_exit_group_rel 0w ms_f ∧
           out_f = {run_name} inp) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_rel svc_write_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ⇒
           (exit_code = 0w ∨ exit_code = 1w) ∧
           list$isPREFIX out_f ({run_name} inp)) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ∧
         exit_code = 0w ⇒
           out_f = {run_name} inp)
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH {prefix}code))
                       (slot_bm_buf_end (LENGTH {prefix}data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\\\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\\\ drule {prefix}compiled_slot_ok \\\\ strip_tac
  \\\\ qspecl_then [`{fn_name}`, `{init_name}`,
                  `{prefix}pan_code`, `{prefix}code`, `{prefix}data`,
                  `info`, `smax`, `{prefix}oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\\\ impl_tac >- simp [{prefix}pan_semantics]
  \\\\ REWRITE_TAC [{run_name}_def]
  \\\\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem {prefix}kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_slot_loaded pan_shim64_words {prefix}code {prefix}data ms0 ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA0 ∧
    aligned 4 ms0.SP_EL0
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH {prefix}code))
                       (slot_bm_buf_end (LENGTH {prefix}data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\\\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\\\ drule {prefix}compiled_slot_ok \\\\ strip_tac
  \\\\ qspecl_then [`{fn_name}`, `{init_name}`,
                  `{prefix}pan_code`, `{prefix}code`, `{prefix}data`,
                  `info`, `smax`, `{prefix}oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\\\ impl_tac >- simp [{prefix}pan_semantics]
  \\\\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
"""


def gen_baremetal_kernel_script(
    kernel_thy: str,
    spec_thy: str,
    prog_thy: str,
    compile_thy: str,
    prefix: str,
    fn_name: str,
    init_name: str,
    run_name: str,
) -> str:
    return f"""(*
  {kernel_thy}: Auto-Generated Zero-OS Bare-Metal EL1h Whole-Binary Theorem & Non-Vacuity.
  ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC.
*)
Theory {kernel_thy}
Ancestors
  hol2panCore panShimSpec panFrameSpec panFrameRunner panFrame64Runner
  panArm8Erasure panShimProof panSlotUtil panCompileLift panCompose
  panBaremetalSpec panBaremetalErasure panBaremetalShimProof panBaremetalCompose
  {spec_thy} {prog_thy} {compile_thy}
  panLang panSem
Libs
  preamble

Theorem {prefix}bm_pan_semantics_local[local]:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (bm_pan_init_state memf (frame64_ffi io)) «main» {prefix}pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run {fn_name} {init_name} io.inputs)) ∧
      (io.write_limit = NONE ⇒ ∃e. MEM e evs ∧ event_is_err 64 e)
Proof
  rpt strip_tac
  \\\\ qspecl_then [`bm_pan_init_state memf (frame64_ffi io)`, `io`] mp_tac {prefix}pan_semantics_any
  \\\\ impl_tac >- simp [bm_pan_init_state_def, bm_slot_buf_mem_ok]
  \\\\ strip_tac \\\\ qexists_tac `evs` \\\\ simp []
QED

Theorem {prefix}bm_kernel_correct:
  ∀ms0:arm8_state.
    pan_bm_loaded {prefix}code {prefix}data ms0 ⇒
      let cb_end = bm_cb_end (LENGTH {prefix}code) in
      let bm_end = bm_bm_buf_end (LENGTH {prefix}data) in
      let cbsp = bm_cbspace (LENGTH {prefix}code) in
      (∃ms1.
         bm_det_run 49 ms0 ms1 ∧
         ms1.PC = BM_CAKE_MAIN ∧
         el1_state_ok ms1 ∧
         (∀(io:frame_io) ffi_if inst_if.
            io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ∧
            bm_interfer_ok_slot cb_end bm_end cbsp
              [ExtCall «send64»; ExtCall «recv64»] (el1_bits_of ms1) ffi_if inst_if ⇒
              let rmc = bm_el1_mc (el1_bits_of ms1)
                          (bm_mc_slot cb_end bm_end
                             [ExtCall «send64»; ExtCall «recv64»] ffi_if inst_if) in
                rmc.target = arm8_target_el1 (el1_bits_of ms1) ∧
                ¬machine_sem rmc (frame64_ffi io) ms1 Fail)) ∧
      (∀(inp:word8 list) inp_f out_f ms_f.
         RTC uart_step_rel (inp, [], ms0) (inp_f, out_f, ms_f) ⇒
           list$isPREFIX out_f ({run_name} inp)) ∧
      (∀fs:word8 list list.
         EVERY (λf. LENGTH f = 64) fs ⇒
           ∃ms_wait.
             RTC uart_step_rel
               (FLAT fs, [], ms0)
               ([], {run_name} (FLAT fs), ms_wait) ∧
             el1_state_ok ms_wait)
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH {prefix}code))
                       (bm_bm_buf_end (LENGTH {prefix}data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\\\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\\\ drule {prefix}compiled_slot_ok \\\\ strip_tac
  \\\\ qspecl_then [`{fn_name}`, `{init_name}`,
                  `{prefix}pan_code`, `{prefix}code`, `{prefix}data`,
                  `info`, `smax`, `{prefix}oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\\\ impl_tac
  >- simp [{prefix}bm_pan_semantics_local,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\\\ REWRITE_TAC [{run_name}_def]
  \\\\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem {prefix}bm_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_bm_loaded {prefix}code {prefix}data ms0 ∧
    ms0.PSTATE.EL = 1w ∧
    ms0.PSTATE.SPS = T ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA ∧
    aligned 4 ms0.SP_EL1
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH {prefix}code))
                       (bm_bm_buf_end (LENGTH {prefix}data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\\\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\\\ drule {prefix}compiled_slot_ok \\\\ strip_tac
  \\\\ qspecl_then [`{fn_name}`, `{init_name}`,
                  `{prefix}pan_code`, `{prefix}code`, `{prefix}data`,
                  `info`, `smax`, `{prefix}oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\\\ impl_tac
  >- simp [{prefix}bm_pan_semantics_local,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\\\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
"""


def run_step(cmd: list[str], cwd: Path, label: str, timeout_s: int = 900) -> None:
    print(f"[hol2pan_build] {label}: {' '.join(cmd)}")
    r = subprocess.run(cmd, cwd=cwd, timeout=timeout_s)
    if r.returncode != 0:
        die(f"{label} failed with exit code {r.returncode}")


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="hol2pan v2 one-command certifying compiler pipeline")
    ap.add_argument("--spec", required=True, help="Path to pure HOL4 *SpecScript.sml")
    ap.add_argument("--fn", required=True, help="Top-level HOL4 step function name")
    ap.add_argument("--target", required=True, choices=("linux_arm64", "baremetal_arm64"))
    ap.add_argument("--out", required=True, help="Output directory inside repository")
    ap.add_argument("--prefix", default="", help="Optional symbol prefix (default: <stem>_)")
    ap.add_argument("--init", default="", help="Initial state constant name (default: <stem>_init)")
    ap.add_argument("--run", default="", help="Byte-stream run spec constant name (default: <stem>_run)")
    ap.add_argument("--helpers", default="", help="Comma-separated helper function names in dependency order")
    ap.add_argument("--tailrecs", default="", help="Comma-separated name:fuel tail-recursive helpers")
    ap.add_argument("--shared-linux-dir", default="", help="Reuse Prog/Compile theories from an existing Linux build dir")
    ap.add_argument("--theorem-catalog", default="", help="Optional theorem catalog path to pin in GATE.manifest")
    ap.add_argument("--theorem-catalog-roots", default="", help="Optional comma-separated theorem catalog roots")
    args = ap.parse_args(argv[1:])

    holdir, _ = check_toolchain_env()
    holmake = str(holdir / "bin" / "Holmake")

    spec_src = Path(args.spec).resolve()
    if not spec_src.is_file():
        die(f"spec file does not exist: {spec_src}")
    out_dir = Path(args.out).resolve()
    if REPO_ROOT not in out_dir.parents and out_dir != REPO_ROOT:
        die(f"--out must lie inside the hol2pan repository ({REPO_ROOT}): {out_dir}")

    meta = parse_spec_metadata(spec_src, args.fn)
    spec_thy = str(meta["spec_thy"])
    stem = str(meta["stem"])
    prefix = args.prefix if args.prefix else f"{stem}_"
    if not prefix.endswith("_"):
        prefix += "_"
    short = prefix[:-1]
    init_name = args.init or str(meta["init_name"])
    run_name = args.run or str(meta["run_name"])
    if not init_name or not run_name:
        die(f"could not infer --init ({init_name}) or --run ({run_name}) from {spec_src}; pass explicitly")

    helpers = [h.strip() for h in args.helpers.split(",") if h.strip()]
    tailrecs: list[tuple[str, int]] = []
    for tok in [t.strip() for t in args.tailrecs.split(",") if t.strip()]:
        if ":" not in tok:
            die(f"invalid --tailrecs entry `{tok}` (expected name:fuel)")
        nm, fl = tok.split(":", 1)
        tailrecs.append((nm.strip(), int(fl.strip())))

    hol_dir = out_dir / "hol4"
    build_dir = out_dir / "build"
    hol_dir.mkdir(parents=True, exist_ok=True)
    build_dir.mkdir(parents=True, exist_ok=True)

    baremetal = args.target == "baremetal_arm64"
    shared_hol: Path | None = None
    if args.shared_linux_dir:
        shared_hol = (Path(args.shared_linux_dir).resolve() / "hol4")
        if not shared_hol.is_dir():
            die(f"--shared-linux-dir missing hol4/: {shared_hol}")

    prog_thy = f"pan_{short}Prog"
    compile_thy = f"pan_{short}Compile"
    kernel_thy = f"pan_{short}BaremetalKernel" if baremetal else f"pan_{short}Kernel"

    if shared_hol is not None:
        spec_dir = shared_hol
        extra_inc = [shared_hol]
        asm_path = (shared_hol.parent / "build" / f"{short}_arm8.S").resolve()
        write_text(hol_dir / "Holmakefile", build_holmakefile(hol_dir, True, extra_inc))
    else:
        spec_dir = hol_dir
        dest_spec = hol_dir / spec_src.name
        if spec_src != dest_spec.resolve():
            shutil.copy2(spec_src, dest_spec)
        write_text(hol_dir / "Holmakefile", build_holmakefile(hol_dir, baremetal, []))
        write_text(
            hol_dir / f"{prog_thy}Script.sml",
            gen_prog_script(
                prog_thy=prog_thy,
                spec_thy=spec_thy,
                prefix=prefix,
                fn_name=args.fn,
                init_name=init_name,
                helpers=helpers,
                tailrecs=tailrecs,
                baremetal=baremetal,
            ),
        )
        asm_path = build_dir / f"{short}_arm8.S"
        write_text(
            hol_dir / f"{compile_thy}Script.sml",
            gen_compile_script(
                compile_thy=compile_thy,
                spec_thy=spec_thy,
                prog_thy=prog_thy,
                prefix=prefix,
                asm_rel=f"../build/{short}_arm8.S",
            ),
        )

    if baremetal:
        write_text(
            hol_dir / f"{kernel_thy}Script.sml",
            gen_baremetal_kernel_script(
                kernel_thy=kernel_thy,
                spec_thy=spec_thy,
                prog_thy=prog_thy,
                compile_thy=compile_thy,
                prefix=prefix,
                fn_name=args.fn,
                init_name=init_name,
                run_name=run_name,
            ),
        )
    else:
        write_text(
            hol_dir / f"{kernel_thy}Script.sml",
            gen_linux_kernel_script(
                kernel_thy=kernel_thy,
                spec_thy=spec_thy,
                prog_thy=prog_thy,
                compile_thy=compile_thy,
                prefix=prefix,
                fn_name=args.fn,
                init_name=init_name,
                run_name=run_name,
            ),
        )

    # 1-3. Build core, runtime targets, compiler, and kernel theories via Holmake (cold-checkout safe)
    run_step([holmake, "--qof", "-j", "1", "--no_prereqs"], REPO_ROOT / "src", "Holmake src/")
    run_step([holmake, "--qof", "-j", "1", "--no_prereqs"], REPO_ROOT / "targets" / "linux_arm64" / "hol4", "Holmake targets/linux_arm64/hol4")
    if baremetal:
        run_step([holmake, "--qof", "-j", "1", "--no_prereqs"], REPO_ROOT / "targets" / "baremetal_arm64" / "hol4", "Holmake targets/baremetal_arm64/hol4")
    run_step([holmake, "--qof", "-j", "1", "--no_prereqs"], REPO_ROOT / "compiler", "Holmake compiler/")
    run_step([holmake, "--qof", "-j", "1", "--no_prereqs"], hol_dir, f"Holmake {hol_dir.relative_to(REPO_ROOT)}")

    if not asm_path.is_file():
        die(f"expected compiled assembly missing: {asm_path}")

    # 4. Link static zero-GC ARM64 ELF
    if baremetal:
        bin_name = f"{short}-baremetal.elf"
        elf_path = build_dir / bin_name
        hash_path = build_dir / "baremetal_bytes_hash.txt"
        run_step(
            ["bash", str(REPO_ROOT / "targets" / "baremetal_arm64" / "shim" / "build_baremetal.sh"),
             str(asm_path), str(build_dir), bin_name],
            REPO_ROOT,
            "Link bare-metal ARM64 ELF",
            timeout_s=300,
        )
    else:
        bin_name = f"{short}-arm64"
        elf_path = build_dir / bin_name
        hash_path = build_dir / "machine_bytes_hash.txt"
        run_step(
            ["bash", str(REPO_ROOT / "targets" / "linux_arm64" / "shim" / "build_elf.sh"),
             str(asm_path), "64", str(build_dir), bin_name],
            REPO_ROOT,
            "Link Linux ARM64 ELF",
            timeout_s=300,
        )

    # 5. Pin SPEC_HASHES.sha256 + GATE.manifest
    rt_linux = REPO_ROOT / "targets" / "linux_arm64" / "hol4"
    rt_bm = REPO_ROOT / "targets" / "baremetal_arm64" / "hol4"
    pinned_files = [
        spec_dir / f"{spec_thy}Script.sml",
        (rt_bm / "panBaremetalSpecScript.sml") if baremetal else (rt_linux / "panShimSpecScript.sml"),
        rt_linux / "panFrameSpecScript.sml",
        rt_linux / "panFrameRunnerScript.sml",
        rt_linux / "panFrame16RunnerScript.sml",
        rt_linux / "panFrame64RunnerScript.sml",
        rt_linux / "panCompileCvScript.sml",
        rt_linux / "panCompileLiftScript.sml",
        rt_linux / "panCompileArm8Lib.sml",
        REPO_ROOT / "src" / "hol2panCoreScript.sml",
        REPO_ROOT / "src" / "hol2panLoopScript.sml",
        REPO_ROOT / "compiler" / "hol2panV2CoreScript.sml",
        REPO_ROOT / "compiler" / "hol2panArenaScript.sml",
    ]
    if baremetal:
        pinned_files.append(rt_linux / "panShimSpecScript.sml")
    spec_hashes_lines = [
        f"{sha256_file(p)}  {p.resolve().relative_to(REPO_ROOT).as_posix()}"
        for p in pinned_files
    ]
    spec_hashes_path = out_dir / "SPEC_HASHES.sha256"
    write_text(spec_hashes_path, "\n".join(spec_hashes_lines) + "\n")

    manifest_path = out_dir / "GATE.manifest"
    prev_cat = ""
    prev_roots = ""
    if manifest_path.is_file():
        for ln in manifest_path.read_text().splitlines():
            if ln.startswith("theorem_catalog="):
                prev_cat = ln.split("=", 1)[1].strip()
            elif ln.startswith("theorem_catalog_roots="):
                prev_roots = ln.split("=", 1)[1].strip()
    cat_val = args.theorem_catalog.strip() or prev_cat
    roots_val = args.theorem_catalog_roots.strip() or prev_roots

    manifest_lines = [
        f"target_mode={'baremetal_arm64_64' if baremetal else 'linux_arm64_64'}",
        f"holmake_dir={hol_dir.relative_to(REPO_ROOT).as_posix()}",
        f"runtime_holmake_dir={('targets/baremetal_arm64/hol4' if baremetal else 'targets/linux_arm64/hol4')}",
        f"spec_dir={spec_dir.relative_to(REPO_ROOT).as_posix()}",
        "compiler_dir=compiler",
        f"binary={elf_path.relative_to(REPO_ROOT).as_posix()}",
        f"hash_file={hash_path.relative_to(REPO_ROOT).as_posix()}",
        f"spec_hashes={spec_hashes_path.relative_to(REPO_ROOT).as_posix()}",
        f"audit_theory={kernel_thy}",
        f"audit_theorem={prefix}{'bm_kernel_correct' if baremetal else 'kernel_correct'}",
        f"nonvacuous_theorem={prefix}{'bm_kernel_nonvacuous' if baremetal else 'kernel_nonvacuous'}",
        f"spec_theory={spec_thy}",
        f"spec_run_const={run_name}",
        f"spec_step_const={args.fn}",
        f"prog_theory={prog_thy}",
        f"wcet_theorem={args.fn}_pan_wcet",
        f"contract_theory={'panBaremetalSpec' if baremetal else 'panShimSpec'}",
        f"compile_theory={compile_thy}",
        f"code_prefix={prefix}",
        f"shim_theory={'panBaremetalShimProof' if baremetal else 'panShimProof'}",
    ]
    if cat_val:
        manifest_lines.append(f"theorem_catalog={cat_val}")
    if roots_val:
        manifest_lines.append(f"theorem_catalog_roots={roots_val}")
    write_text(manifest_path, "\n".join(manifest_lines) + "\n")

    # 6. Run Iron-Law Gate
    run_step(
        [sys.executable, str(REPO_ROOT / "scripts" / "iron_law.py"), "--manifest", str(manifest_path)],
        REPO_ROOT,
        "Run Iron-Law Gate",
        timeout_s=900,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
