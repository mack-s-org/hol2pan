#!/usr/bin/env python3
"""Anti-Hardcoding Randomized Program Torture Suite for hol2pan (10/10 Required).

Dynamically generates N (default 10) brand-new random bounded HOL4 programs featuring:
  - Random 64-bit word constants
  - Flat `Datatype` state records (2..5 word64 fields)
  - Nested `if/then/else` (signed + unsigned comparisons)
  - Multi-step `let` chains
  - Bitwise operations (`&&`, `||`, `⊕`, `<<`, `>>>`) + wrapping word arithmetic
  - Bounded `FUNPOW k` loops (`k` in 3..8)

For EVERY generated program:
  1. Automatically translates & proves WCET (`HYP=0`, exact `WCET >= 1`) via `hol2panLib.pan_translate`.
  2. Compiles to zero-GC ARM64 via `panCompileArm8Lib.compile_pan_to_arm8` (`code_bytes <= 16,384`).
  3. Links static non-PIE ARM64 ELF (`gap_bytes=0`, zero libc, zero rogue `svc #0`).
  4. Certifies through the full Iron-Law Gate (`scripts/iron_law.py`, exact `Term.aconv`, `end_to_end=true`).
  5. Evaluates random 64-byte test streams with HOL4 `EVAL` and verifies exact bit-for-bit
     agreement against live ARM64 execution inside Docker `forge-arm64-tools:bookworm`.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import random
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def rand_w64_lit(rng: random.Random) -> str:
    # Keep literals cleanly within positive word64 hex syntax
    v = rng.getrandbits(63)
    return f"(0x{v:016x}w:word64)"


def rand_expr(rng: random.Random, vars_pool: list[str], depth: int) -> str:
    if depth <= 0 or rng.random() < 0.25:
        if rng.random() < 0.7:
            return rng.choice(vars_pool)
        return rand_w64_lit(rng)
    kind = rng.choice(["add", "sub", "and", "or", "xor", "shl", "lsr", "ite"])
    if kind in ("add", "sub", "and", "or", "xor"):
        a = rand_expr(rng, vars_pool, depth - 1)
        b = rand_expr(rng, vars_pool, depth - 1)
        op = {"add": "+", "sub": "-", "and": "&&", "or": "||", "xor": "⊕"}[kind]
        return f"({a} {op} {b})"
    if kind in ("shl", "lsr"):
        a = rand_expr(rng, vars_pool, depth - 1)
        sh = rng.randint(1, 31)
        op = "<<" if kind == "shl" else ">>>"
        return f"({a} {op} {sh})"
    # ite with signed or unsigned comparison
    a = rand_expr(rng, vars_pool, depth - 1)
    b = rand_expr(rng, vars_pool, depth - 1)
    t_br = rand_expr(rng, vars_pool, depth - 1)
    f_br = rand_expr(rng, vars_pool, depth - 1)
    cmp_op = rng.choice(["<₊", "≤₊", ">₊", "<", ">", "="])
    return f"(if {a} {cmp_op} {b} then {t_br} else {f_br})"


def generate_random_program(idx: int, seed: int) -> dict:
    rng = random.Random(seed)
    n_fields = rng.randint(2, 5)
    fields = [f"f{k}" for k in range(n_fields)]
    init_vals = [rng.getrandbits(48) for _ in range(n_fields)]
    use_loop = (idx % 2 == 0)
    loop_k = rng.randint(3, 8)

    spec_lines = [
        f"Theory pan_rand{idx}Spec",
        "Ancestors",
        "  panFrameSpec words arithmetic list",
        "Libs",
        "  preamble",
        "",
        "Datatype:",
        f"  rand{idx}_st = <|",
    ]
    for k, fn in enumerate(fields):
        sep = ";" if k + 1 < n_fields else ""
        spec_lines.append(f"    {fn} : word64{sep}")
    spec_lines += [
        "  |>",
        "End",
        "",
        f"Definition rand{idx}_init_def:",
        f"  rand{idx}_init : rand{idx}_st = <| "
        + "; ".join(f"{fn} := {v}w" for fn, v in zip(fields, init_vals))
        + " |>",
        "End",
        "",
    ]

    if use_loop:
        # Bounded FUNPOW helper operating on rand{idx}_st
        mix_pool = [f"s.{fn}" for fn in fields]
        spec_lines += [
            f"Definition rand{idx}_round_def:",
            f"  rand{idx}_round (s:rand{idx}_st) : rand{idx}_st =",
        ]
        # 2 let bindings + record update
        e_a = rand_expr(rng, mix_pool, 2)
        e_b = rand_expr(rng, mix_pool + ["t0"], 2)
        spec_lines.append(f"    let t0 = {e_a} in")
        spec_lines.append(f"    let t1 = {e_b} in")
        upd_pool = mix_pool + ["t0", "t1"]
        rec_fields = [f"{fn} := {rand_expr(rng, upd_pool, 1)}" for fn in fields]
        spec_lines.append("      <| " + "; ".join(rec_fields) + " |>")
        spec_lines += ["End", ""]

    # Main step function: (st:rand{idx}_st) (req:pan_frame64) : rand{idx}_st # pan_frame64
    base_pool = [f"st.{fn}" for fn in fields] + [f"req.w{k}" for k in range(8)]
    spec_lines += [
        f"Definition rand{idx}_step_def:",
        f"  rand{idx}_step (st:rand{idx}_st) (req:pan_frame64) : rand{idx}_st # pan_frame64 =",
    ]
    cur_pool = list(base_pool)
    for lv in range(4):
        expr = rand_expr(rng, cur_pool, 2)
        spec_lines.append(f"    let v{lv} = {expr} in")
        cur_pool.append(f"v{lv}")

    st_assigns = [f"{fn} := {rand_expr(rng, cur_pool, 2)}" for fn in fields]
    spec_lines.append("    let st0 = <| " + "; ".join(st_assigns) + " |> in")
    if use_loop:
        spec_lines.append(f"    let st' = FUNPOW (λx. rand{idx}_round x) {loop_k} st0 in")
    else:
        spec_lines.append("    let st' = st0 in")
    out_pool = [f"st'.{fn}" for fn in fields] + [f"v{lv}" for lv in range(4)] + ["req.w7"]
    resp_assigns = [f"w{k} := {rand_expr(rng, out_pool, 1)}" for k in range(8)]
    spec_lines.append("    let resp = <| " + "; ".join(resp_assigns) + " |> in")
    spec_lines += [
        "      (st', resp)",
        "End",
        "",
        f"Definition rand{idx}_run_def:",
        f"  rand{idx}_run (inp:word8 list) : word8 list =",
        f"    FLAT (SND (frame64_run rand{idx}_step rand{idx}_init (chunks64 inp)))",
        "End",
        "",
    ]

    shape_ones = "; ".join(["One"] * n_fields)
    init_consts = "; ".join(f"Const {v}" for v in init_vals)
    to_st_fields = "; ".join(f"w64_v r.{fn}" for fn in fields)

    if use_loop:
        trans_block = [
            f"val round_res = hol2panLib.pan_translate pan_rand{idx}SpecTheory.rand{idx}_round_def;",
            f"val step_res  = hol2panLib.pan_translate pan_rand{idx}SpecTheory.rand{idx}_step_def;",
            f"val rand{idx}_round_pan_decl_def = #decl_def round_res;",
            f"val rand{idx}_round_pan_body_def = #body_def round_res;",
            f"val rand{idx}_step_pan_decl_def  = #decl_def step_res;",
            f"val rand{idx}_step_pan_body_def  = #body_def step_res;",
            f"val rand{idx}_step_pan_wcet      = #wcet_thm step_res;",
            "val k_step_tm = numSyntax.term_of_int (#wcet step_res);",
        ]
        extra_decls = f";\n     rand{idx}_round_pan_decl"
        extra_wf = f" rand{idx}_round_pan_decl_def, rand{idx}_round_pan_body_def,"
        extra_code_map = f"\n          |+ («rand{idx}_round», ([(«p0_s», rand{idx}_st_sh)], rand{idx}_round_pan_body, rand{idx}_st_sh))"
    else:
        trans_block = [
            f"val step_res = hol2panLib.pan_translate pan_rand{idx}SpecTheory.rand{idx}_step_def;",
            f"val rand{idx}_step_pan_decl_def  = #decl_def step_res;",
            f"val rand{idx}_step_pan_body_def  = #body_def step_res;",
            f"val rand{idx}_step_pan_wcet      = #wcet_thm step_res;",
            "val k_step_tm = numSyntax.term_of_int (#wcet step_res);",
        ]
        extra_decls = ""
        extra_wf = ""
        extra_code_map = ""

    trans_block_str = "\n".join(trans_block)
    prog_src = rf"""Theory pan_rand{idx}Prog
Ancestors
  hol2panCore hol2panLoop panShimSpec panFrameSpec panFrameRunner
  panFrame64Runner panSlotUtil panCompileLift pan_rand{idx}Spec
  panLang panSem pan_globals pan_to_targetProof
Libs
  preamble hol2panLib

{trans_block_str}

Definition rand{idx}_st_sh_def:
  rand{idx}_st_sh : shape = Comb [{shape_ones}]
End

Definition rand{idx}_init_exp_def:
  rand{idx}_init_exp : panLang$exp = RStruct [{init_consts}]
End

Definition rand{idx}_pan_code_def:
  rand{idx}_pan_code : panLang$decl list =
    [pan_frame64_main_decl «rand{idx}_step» rand{idx}_st_sh rand{idx}_init_exp;
     rand{idx}_step_pan_decl{extra_decls}]
End

Theorem rand{idx}_pan_code_wf:
  pancake_good_code rand{idx}_pan_code ∧
  distinct_params (functions rand{idx}_pan_code) ∧
  ALL_DISTINCT (MAP FST (functions rand{idx}_pan_code)) ∧
  size_of_eids rand{idx}_pan_code < dimword (:64) ∧
  dec_shapes rand{idx}_pan_code = [] ∧
  decs_stcnames [] rand{idx}_pan_code = SOME []
Proof
  simp [rand{idx}_pan_code_def, pan_frame64_main_decl_def,
        rand{idx}_step_pan_decl_def, rand{idx}_step_pan_body_def,{extra_wf}
        rand{idx}_st_sh_def, rand{idx}_init_exp_def,
        pan_frame64_body_def, pan_frame64_while_def, pan_frame64_while_body_def,
        pan_frame64_sh_def, pan_load_le64_exp_def, pan_store_le64_prog_def,
        pan_to_targetProofTheory.pancake_good_code_def,
        panLangTheory.functions_def, panLangTheory.size_of_eids_def,
        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
  \\ EVAL_TAC \\ simp []
QED

Theorem rand{idx}_pan_semantics:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (pan_init_state memf (frame64_ffi io)) «main» rand{idx}_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run rand{idx}_step rand{idx}_init io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `to_st = (λr:rand{idx}_st. RStruct [{to_st_fields}])`
  \\ qabbrev_tac `s0 = pan_init_state memf (frame64_ffi io)`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY
          |+ («main», ([], pan_frame64_body «rand{idx}_step» rand{idx}_st_sh rand{idx}_init_exp, One))
          |+ («rand{idx}_step», ([(«p0_st», rand{idx}_st_sh); («p1_req», pan_frame64_sh)],
                                 rand{idx}_step_pan_body, Comb [rand{idx}_st_sh; pan_frame64_sh])){extra_code_map} |>`
  \\ `evaluate_decls (s0 with structs := []) rand{idx}_pan_code = SOME s_init` by (
       simp [rand{idx}_pan_code_def, pan_frame64_main_decl_def,
             rand{idx}_step_pan_decl_def,{extra_wf}
             rand{idx}_st_sh_def, pan_frame64_sh_def,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ `(λr:pan_frame64. RStruct [w64_v r.w0; w64_v r.w1; w64_v r.w2; w64_v r.w3;
                                w64_v r.w4; w64_v r.w5; w64_v r.w6; w64_v r.w7]) = pan_frame64_v` by
       simp [FUN_EQ_THM, pan_frame64_v_def, w64_v_def]
  \\ qspecl_then [`io`, `rand{idx}_init`, `rand{idx}_step`, `to_st`, `rand{idx}_st_sh`,
                  `rand{idx}_init_exp`, `«rand{idx}_step»`, `«p0_st»`, `«p1_req»`,
                  `rand{idx}_step_pan_body`, `^(k_step_tm)`, `rand{idx}_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame64_semantics_decls
  \\ impl_tac
  >- (
    simp [rand{idx}_pan_code_wf, rand{idx}_st_sh_def, rand{idx}_init_exp_def, rand{idx}_init_def,
          Abbr `to_st`, Abbr `s_init`, Abbr `s0`, pan_init_state_def, FLOOKUP_UPDATE,
          no_named_def, shape_of_simps, panSemTheory.shape_of_def, panSemTheory.eval_def, OPT_MMAP_def,
          integer_wordTheory.i2w_pos, w64_v_def, pan_slot_buf_mem_ok]
    \\ rpt strip_tac
    \\ qspecl_then [`x`, `f`, `st`] mp_tac rand{idx}_step_pan_wcet
    \\ simp [FLOOKUP_UPDATE, w64_v_def, pan_frame64_v_def])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED
"""

    compile_src = rf"""Theory pan_rand{idx}Compile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_rand{idx}Spec pan_rand{idx}Prog
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {{
    prefix          = "rand{idx}_",
    pan_code_def    = pan_rand{idx}ProgTheory.rand{idx}_pan_code_def,
    output_filename = "../build/rand{idx}_arm8.S"
  }};

val rand{idx}_compiled_raw = save_thm ("rand{idx}_compiled_raw", #compiled_thm compiled);

Theorem rand{idx}_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» rand{idx}_pan_code
        rand{idx}_code rand{idx}_data info smax rand{idx}_oracle mc0 ∧
      0 < LENGTH rand{idx}_code ∧
      LENGTH rand{idx}_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH rand{idx}_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule rand{idx}_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, rand{idx}_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\ simp []
QED
"""

    kernel_src = rf"""Theory pan_rand{idx}Kernel
Ancestors
  panShimSpec panFrameSpec panArm8Erasure panShimProof panSlotUtil
  panCompileLift panCompose
  pan_rand{idx}Spec pan_rand{idx}Prog pan_rand{idx}Compile
Libs
  preamble

Theorem rand{idx}_kernel_correct:
  ∀ms0:arm8_state.
    pan_slot_loaded pan_shim64_words rand{idx}_code rand{idx}_data ms0 ⇒
      let ms1 = FUNPOW arm8$Next 43 ms0 in
      let cb_end = slot_cb_end (LENGTH rand{idx}_code) in
      let bm_end = slot_bm_buf_end (LENGTH rand{idx}_data) in
      let cbsp = slot_cbspace (LENGTH rand{idx}_code) in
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
           out_f = rand{idx}_run inp) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_rel svc_write_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ⇒
           (exit_code = 0w ∨ exit_code = 1w) ∧
           list$isPREFIX out_f (rand{idx}_run inp)) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ∧
         exit_code = 0w ⇒
           out_f = rand{idx}_run inp)
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH rand{idx}_code))
                       (slot_bm_buf_end (LENGTH rand{idx}_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule rand{idx}_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`rand{idx}_step`, `rand{idx}_init`,
                  `rand{idx}_pan_code`, `rand{idx}_code`, `rand{idx}_data`,
                  `info`, `smax`, `rand{idx}_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac
  >- simp [rand{idx}_pan_semantics]
  \\ REWRITE_TAC [rand{idx}_run_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem rand{idx}_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_slot_loaded pan_shim64_words rand{idx}_code rand{idx}_data ms0 ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA0 ∧
    aligned 4 ms0.SP_EL0
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH rand{idx}_code))
                       (slot_bm_buf_end (LENGTH rand{idx}_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule rand{idx}_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`rand{idx}_step`, `rand{idx}_init`,
                  `rand{idx}_pan_code`, `rand{idx}_code`, `rand{idx}_data`,
                  `info`, `smax`, `rand{idx}_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac
  >- simp [rand{idx}_pan_semantics]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
"""

    test_bytes = bytes(rng.getrandbits(8) for _ in range(4 * 64))
    return {
        "idx": idx,
        "seed": seed,
        "n_fields": n_fields,
        "use_loop": use_loop,
        "loop_k": loop_k if use_loop else 0,
        "spec_src": "\n".join(spec_lines),
        "prog_src": prog_src,
        "compile_src": compile_src,
        "kernel_src": kernel_src,
        "test_bytes": test_bytes,
    }


def eval_in_hol4(hol_dir: Path, idx: int, inp: bytes) -> bytes:
    hol_bin = shutil.which("hol")
    assert hol_bin is not None
    cakeml = os.environ["CAKEMLDIR"]
    heap = f"{cakeml}/cv_translator/cake_compile_heap"
    byte_list = "[" + "; ".join(f"{b}w:word8" for b in inp) + "]"
    script = f"""
load "pan_rand{idx}SpecTheory";
val th = EVAL ``pan_rand{idx}Spec$rand{idx}_run {byte_list}``;
val (elems, _) = listSyntax.dest_list (rhs (concl th));
val hex = String.concat (map (fn w =>
  let val n = Arbnum.toInt (wordsSyntax.dest_word_literal w)
      val s = Int.fmt StringCvt.HEX n
  in if size s = 1 then "0" ^ s else s end) elems);
val _ = print ("HOL4_EVAL_HEX=" ^ hex ^ "\\n");
val _ = OS.Process.exit OS.Process.success;
"""
    r = subprocess.run(
        [hol_bin, "--zero", f"--holstate={heap}"],
        cwd=hol_dir,
        input=script,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if r.returncode != 0:
        raise RuntimeError(f"HOL4 EVAL failed for rand{idx}:\n{r.stdout}\n{r.stderr}")
    m = re.search(r"HOL4_EVAL_HEX=([0-9A-Fa-f]+)", r.stdout)
    if not m:
        raise RuntimeError(f"Missing HOL4_EVAL_HEX in output:\n{r.stdout}")
    return bytes.fromhex(m.group(1))


def run_arm64_binary(rel_bin: str, inp: bytes) -> bytes:
    img = os.environ.get("HOL2PAN_ARM64_DOCKER_IMAGE", "forge-arm64-tools:bookworm")
    r = subprocess.run(
        [
            "docker", "run", "--rm", "-i", "--platform", "linux/arm64",
            "-v", f"{ROOT}:/repo",
            img,
            f"/repo/{rel_bin}",
        ],
        input=inp,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=30,
    )
    if r.returncode != 0:
        raise RuntimeError(f"ARM64 exec failed (rc={r.returncode}): {r.stderr.decode(errors='replace')}")
    return r.stdout


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=10)
    ap.add_argument("--base-seed", type=int, default=20261130)
    ap.add_argument("--keep-tmp", action="store_true")
    args = ap.parse_args()

    tmp_root = ROOT / ".tmp_random_suite"
    if tmp_root.exists():
        shutil.rmtree(tmp_root)
    tmp_root.mkdir(parents=True)

    holmakefile_tpl = (ROOT / "examples" / "01_actuator_clamp" / "hol4" / "Holmakefile").read_text()
    pinned_common = [
        "targets/linux_arm64/hol4/panShimSpecScript.sml",
        "targets/linux_arm64/hol4/panFrameSpecScript.sml",
        "targets/linux_arm64/hol4/panFrameRunnerScript.sml",
        "targets/linux_arm64/hol4/panFrame16RunnerScript.sml",
        "targets/linux_arm64/hol4/panFrame64RunnerScript.sml",
        "targets/linux_arm64/hol4/panCompileCvScript.sml",
        "targets/linux_arm64/hol4/panCompileLiftScript.sml",
        "targets/linux_arm64/hol4/panCompileArm8Lib.sml",
        "src/hol2panCoreScript.sml",
        "src/hol2panLoopScript.sml",
    ]
    pinned_common_lines = "".join(
        f"{hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()}  {rel}\n"
        for rel in pinned_common
    )

    results = []
    try:
        for i in range(args.count):
            seed = args.base_seed + i * 7919
            prog = generate_random_program(i, seed)
            ex_dir = tmp_root / f"rand{i}"
            hol_dir = ex_dir / "hol4"
            build_dir = ex_dir / "build"
            hol_dir.mkdir(parents=True)
            build_dir.mkdir(parents=True)

            (hol_dir / "Holmakefile").write_text(holmakefile_tpl)
            spec_p = hol_dir / f"pan_rand{i}SpecScript.sml"
            spec_p.write_text(prog["spec_src"])
            (hol_dir / f"pan_rand{i}ProgScript.sml").write_text(prog["prog_src"])
            (hol_dir / f"pan_rand{i}CompileScript.sml").write_text(prog["compile_src"])
            (hol_dir / f"pan_rand{i}KernelScript.sml").write_text(prog["kernel_src"])

            spec_sha = hashlib.sha256(spec_p.read_bytes()).hexdigest()
            rel_ex = ex_dir.relative_to(ROOT).as_posix()
            (ex_dir / "SPEC_HASHES.sha256").write_text(
                f"{spec_sha}  {rel_ex}/hol4/pan_rand{i}SpecScript.sml\n"
                + pinned_common_lines
            )
            (ex_dir / "GATE.manifest").write_text(
                f"target_mode=linux_arm64_64\n"
                f"holmake_dir={rel_ex}/hol4\n"
                f"runtime_holmake_dir=targets/linux_arm64/hol4\n"
                f"binary={rel_ex}/build/rand{i}\n"
                f"hash_file={rel_ex}/build/machine_bytes_hash.txt\n"
                f"spec_hashes={rel_ex}/SPEC_HASHES.sha256\n"
                f"audit_theory=pan_rand{i}Kernel\n"
                f"audit_theorem=rand{i}_kernel_correct\n"
                f"nonvacuous_theorem=rand{i}_kernel_nonvacuous\n"
                f"spec_theory=pan_rand{i}Spec\n"
                f"spec_run_const=rand{i}_run\n"
                f"spec_step_const=rand{idx if False else i}_step\n"
                f"prog_theory=pan_rand{i}Prog\n"
                f"wcet_theorem=rand{i}_step_pan_wcet\n"
                f"contract_theory=panShimSpec\n"
                f"compile_theory=pan_rand{i}Compile\n"
                f"code_prefix=rand{i}_\n"
                f"shim_theory=panShimProof\n"
            )

            print(
                f"[rand{i}] seed={seed} fields={prog['n_fields']} "
                f"funpow={prog['loop_k']} building HOL4 theories...",
                flush=True,
            )
            hm = subprocess.run(
                ["gtimeout", "300", "Holmake", "--qof", "-j", "1", "--no_prereqs"],
                cwd=hol_dir,
                capture_output=True,
                text=True,
            )
            if hm.returncode != 0:
                print(hm.stdout[-2000:])
                print(hm.stderr[-2000:], file=sys.stderr)
                raise RuntimeError(f"rand{i} Holmake failed (exit {hm.returncode})")

            # Link static zero-GC ARM64 ELF
            be = subprocess.run(
                [
                    str(ROOT / "targets" / "linux_arm64" / "shim" / "build_elf.sh"),
                    str(build_dir / f"rand{i}_arm8.S"),
                    "64",
                    str(build_dir),
                    f"rand{i}",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            if be.returncode != 0:
                raise RuntimeError(f"rand{i} build_elf failed:\n{be.stdout}\n{be.stderr}")

            # Certify through Iron-Law Gate (Term.aconv + WCET + code_bytes <= 16384 + gap_bytes = 0)
            gr = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "scripts" / "iron_law.py"),
                    "--manifest",
                    str(ex_dir / "GATE.manifest"),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            if gr.returncode != 0 or "end_to_end=true" not in gr.stdout:
                raise RuntimeError(f"rand{i} iron_law FAILED:\n{gr.stdout}\n{gr.stderr}")

            # Match HOL4 EVAL against live ARM64 execution!
            hol_out = eval_in_hol4(hol_dir, i, prog["test_bytes"])
            live_out = run_arm64_binary(f"{rel_ex}/build/rand{i}", prog["test_bytes"])
            if hol_out != live_out:
                raise AssertionError(
                    f"rand{i} HOL4 EVAL != live ARM64:\n"
                    f"  hol ={hol_out[:64].hex()}\n"
                    f"  live={live_out[:64].hex()}"
                )

            gate_line = gr.stdout.strip().splitlines()[-1]
            print(f"[rand{i}] PASS {gate_line} eval_eq_live=true", flush=True)
            results.append((i, seed, prog["loop_k"], gate_line))
    finally:
        if not args.keep_tmp and tmp_root.exists():
            shutil.rmtree(tmp_root)

    print(f"RANDOM_SUITE_PASS {len(results)}/{args.count} (zero hardcoding, 100% Term.aconv + live ARM64 == HOL4 EVAL)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
