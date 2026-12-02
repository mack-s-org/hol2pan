# hol2pan

`hol2pan` is a certifying (proof-producing LCF) compiler from a bounded, zero-GC subset of HOL4 to CakeML's Pancake language and static ARM64 machine code (BSD-3-Clause).

It builds on unmodified upstream HOL4 and CakeML (`$CAKEMLDIR/pancake`) with zero C, zero `libc`, zero garbage collector, and zero external SMT solvers in the trusted computing base.

## Developer API

Translate any pure HOL4 definition in the bounded fragment with one line:

```sml
val res = hol2panLib.pan_translate f_def;
```

`pan_translate` runs a sub-10 ms subset pre-checker (`hol2panCheck`), synthesizes a Pancake function declaration (`#decl_def res`), and proves an exact termination + Worst-Case Execution Time (`WCET`) theorem (`#wcet_thm res`) inside the HOL4 kernel with a concrete tick numeral `K >= 1`:

```hol
⊢ ∀args s.
    s.clock ≥ K ∧ <param/code lookups> ⇒
    ∃s'.
      panSem$evaluate (f_pan_body, s) = (SOME (Return (to_val (f args))), s') ∧
      s'.clock ≥ s.clock - K ∧
      same_non_locals s' s
```

No `res ≠ SOME Error` or `s.clock = 0` escape hatches are permitted.

## Supported Bounded Fragment

- Types: `word64`, `word8`, `bool`, flat tuples, and monomorphic single-constructor `Datatype` records (`panLang` `One` / `Comb` shapes, `<= 32` words).
- Operations: wrapping word arithmetic (`+`, `-`, `*`, unary `-`), bitwise ops (`&&`, `||`, `⊕`, `~`), fixed shifts/rotates (`<<`, `>>>`, `>>`, `ROR`), signed/unsigned comparisons, `w2w`, `word_extract`, `let`, `if/then/else`, previously translated helper calls, and fixed-count `FUNPOW k` loops (`O(1)` code size via Pancake `While`).
- Forbidden (rejected in `~1 ms` by `hol2panCheck`): dynamic lists, closures, unbounded `:num` runtime values, recursive datatypes, heap allocation.

## Measured Certified Binaries

All 5 binaries below built cleanly from a cold `Holmake cleanAll` replay, certified `end_to_end=true` by `scripts/iron_law.py` (exact `Term.aconv`, `∃ms0` non-vacuity, `gap_bytes = 0`, `code_bytes <= 16,384`, zero rogue `svc #0`), and passed live execution tests.

| Kernel | Target | `code_bytes` | `shim_bytes` | `wcet_ticks` | `gap_bytes` | Live Test | Binary SHA-256 (prefix) |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `examples/01_clamp16` | Linux ARM64 (16B frame) | 1,968 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `3282a198041247f2` |
| `examples/01_actuator_clamp` | Linux ARM64 (64B frame) | 4,472 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `3f5b729b5cfe3159` |
| `examples/01_actuator_clamp/baremetal` | **Zero-OS EL1h ARM64** (PL011 UART, `0 svc #0`) | 4,472 B | 340 B | 1 | 0 | `BAREMETAL_QEMU_PASS` (`qemu-system-aarch64 -M virt`) | `83bcbf1f4647940e` |
| `examples/02_guardrail_cap` | Linux ARM64 (64B frame) | 4,372 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `48642c1b1c50cda1` |
| `examples/03_sha256_pow_tarpit` | Linux ARM64 (64B frame, 64-round SHA-256) | 10,180 B | 440 B | 321 | 0 | `LIVE_ARM64_PASS` (Docker) | `1e814ff3031dc7b2` |

Compared against full-runtime CakeML ARM64 binaries that embed the CakeML GC/runtime (`~74–105 KB` of machine code), `hol2pan` zero-GC binaries emit `1,968–10,180 B` of Pancake machine code (`~7.3x–37.8x` smaller, strictly enforced under a `16,384 B` zero-GC cap).

### Zero-OS Bare-Metal ARM64 Unikernel

`examples/01_actuator_clamp/baremetal` executes the exact same certified `4,472 B` Pancake code directly from EL1h CPU reset (`PC = 0x40020000`) on `qemu-system-aarch64 -M virt` over PL011 UART0 MMIO (`0x09000000`) with `0` lines of Linux, `0` `svc #0` instructions in the entire ELF, `340 B` of proved assembly shim, and measured QEMU boot-to-first-reply latency of `306.04 ms` (`209.63–454.28 ms` across runs).

## Verification & Anti-Hardcoding Evidence

- **Theorem Catalog ([docs/THEOREM_CATALOG.md](docs/THEOREM_CATALOG.md)):** Auto-exported directly from compiled `.dat` files across all 5 kernel roots and verified byte-for-byte by `scripts/iron_law.py`: `34` owned theories, `418` definitions, `505` theorems, `0` hypotheses, `[DISK_THM]` oracles only, `[]` direct axioms, and the exact 4 foundational `bool` axioms (`BOOL_CASES_AX`, `ETA_AX`, `INFINITY_AX`, `SELECT_AX`) across the full transitive ancestry closure.
- **Anti-Hardcoding Randomized Suite (`scripts/test_hol2pan_random.py`):** `10/10` distinct freshly generated bounded HOL4 programs (seeds `20261130..20332401`, random 64-bit constants, 2–5 field records, nested signed/unsigned `if/else`, `let` chains, bitwise ops, bounded `FUNPOW 4..7` loops) automatically translated, proved (`wcet_ticks=1..22`), compiled (`code_bytes=4,128..5,564 B`, `shim_bytes=440 B`, `gap_bytes=0`), certified `end_to_end=true` via full `Holmake` replay, and matched HOL4 `EVAL` bit-for-bit on live ARM64 execution.
- **Gate Negative Controls (`scripts/tests/test_hol2pan_gate.py`):** `10/10` planted attacks rejected:
  1. Buried ancestor `cheat` (`CHEAT_FOUND` + kernel oracle tag)
  2. All 5 weakened/forged WCET escapes (`WCET_CLOCK_BOUND_ZERO`, `WCET_CONJ1_NOT_EQ`, `WCET_UNEXPECTED_ANTECEDENT`, `WCET_BODY_NOT_COMPILED`, `WCET_UNTRUSTED_REP_FN`)
  3. Shadowed spec constants (`WCET_SPEC_STEP_MISMATCH` and `EXACT_TERM_MISMATCH` via kernel `Term.aconv`)
  4. 1-bit flipped ELF `.text` even with updated SHA-256 (`CODE_BYTE_MISMATCH`)
  5. Rogue `svc #0` inside Pancake code (`ROGUE_SVC0_DETECTED`)
  6. Oversized `16,388 B` GC leak rejected by BOTH `elf64_check.py` (`ZERO_GC_CODE_SIZE_EXCEEDED`) and `hol_audit.sml` (`ZERO_GC_CODE_LIMIT_EXCEEDED`)
  7. Unsupported `:word64 list` rejected by `hol2panCheck` in `1 ms`
  8. `--skip-holmake` disallowed (`SKIP_HOLMAKE_DISALLOWED`) and example-root C rejected (`BANNED_C_SOURCE`)
  9. Vacuous `F ⇒ compiled_slot_ok` rejected via exact kernel `Term.aconv` (`COMPILED_SLOT_OK_EXACT_MISMATCH`)
  10. Dead-code WCET decoy (`main` calling uncertified function) rejected via canonical `main` binding (`WCET_MAIN_CALLEE_MISMATCH`)

## Trust Boundary

The trusted computing base consists of:
1. HOL4 kernel (`stdknl`) and the 4 foundational `bool` axioms (`BOOL_CASES_AX`, `ETA_AX`, `INFINITY_AX`, `SELECT_AX`).
2. The formal ARMv8 L3 ISA model (`arm8Theory`), CakeML's `targetSem`, and the pinned specification files hashed in each example's `SPEC_HASHES.sha256`.
3. The gate scripts (`scripts/iron_law.py`, `scripts/hol_audit.sml`, `scripts/elf64_check.py`).

Every proof script, translator pass (`src/`), compilation pass (`panCompileArm8Lib`), Linux/bare-metal shim proof (`targets/`), and generated kernel theorem is checked directly by the HOL4 kernel and verified by `Term.aconv` and byte-for-byte ELF checks.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
