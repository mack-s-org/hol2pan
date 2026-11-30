# hol2pan Agent & Engineering Rules

Standalone certifying (proof-producing LCF) HOL4 to Pancake zero-GC ARM64 compiler.

## Core Laws

- Never modify upstream `$CAKEMLDIR` or `$HOLDIR` source files, and never modify `/Users/mackianni/forge-iron`.
- Zero `cheat`, `cheat_tac`, `admit`, `mk_thm`, `mk_oracle_thm`, `new_axiom`, `add_tag`, `adjoin_to_theory`, or external SMT solvers.
- Every exported theorem MUST have `HYP_COUNT=0`, `ORACLES=[DISK_THM]`, `DIRECT_AXIOMS=[]`, and only the 4 foundational `bool` axioms across all transitive ancestors.
- Ban `res <> SOME Error` and `s.clock = 0` vacuous escape hatches. Every translated function MUST carry a machine-checked exact termination and concrete `WCET` tick-bound theorem.
- Record measured results only. Keep commands that did not run apart from actual exit codes.
- Use short sentences and active voice (ASD-STE100 style).

## Proving-Speed & Build Rules

- Use `scripts/holctl` (`scripts/hol_repl.py`) for interactive tactic search with 5.0s `TimeLimit`.
- Wrap all `Holmake --qof -j 1 --no_prereqs` builds in the foreground with `gtimeout`.
- Keep `*Script.sml` files concise (`<= 350` lines soft target); split helper lemmas cleanly.
- Never commit `*.heap`, `*.dumpedheap`, `*.uo`, `*.ui`, `*Theory.dat`, or scratch `dbg_*.sml` files.

## HOL4 Fast-Path Rules

- Never pass `WORD_ADD_COMM` directly to `simp []` or `REWRITE_TAC` (use `AC`, `WORD_ARITH_ss`, or `blastLib.BBLAST_TAC`).
- Use `blastLib.BBLAST_TAC` for fixed-width word bounds and bitfield identities; prove `:num` bounds before word conversions.
- Avoid variable names `addr`, `rem`, `cnt`, and `target` that collide with `asm$`, `integer$`, or `targetSem$` constants.
- Use `MATCH_MP_TAC` instead of `irule` when a rule's conclusion is a conjunction matching a conjunctive goal.
- Parenthesize `(t1 \\ t2 >- t3)` when `>-` follows a tactic producing multiple subgoals.
