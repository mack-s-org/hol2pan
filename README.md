# hol2pan

`hol2pan` is a certifying (proof-producing LCF) compiler from a bounded, zero-GC subset of HOL4 to CakeML's Pancake language and static ARM64 machine code (BSD-3-Clause).

It builds on unmodified upstream HOL4 and CakeML (`$CAKEMLDIR/pancake`) with zero C, zero `libc`, zero garbage collector, and zero external SMT solvers in the trusted computing base.

## hol2pan v2: Zero-Manual-AST Certifying Pipeline

`hol2pan v2` (`compiler/hol2panTransLib.sml`, `compiler/hol2panV2CoreScript.sml`, `compiler/hol2panArenaScript.sml`, and `scripts/hol2pan_build.py`) compiles pure HOL4 specifications directly to certified Linux ARM64 ELF binaries or zero-OS bare-metal EL1h ARM64 images with **zero hand-written Pancake ASTs** and **zero hand-written `*_pan_semantics` proofs**:

```bash
export HOLDIR=/path/to/HOL
export CAKEMLDIR=/path/to/cakeml

python3 scripts/hol2pan_build.py \
  --spec examples/06_auth_frame_cell/hol4/pan_authcellSpecScript.sml \
  --fn authcell_step \
  --target linux_arm64 \
  --out examples/06_auth_frame_cell \
  --helpers bswap32x2,sha256_k,sha256_round,sha256_compress,mac_pair_ok,hmac_check_pkt
```

`hol2pan_build.py` runs four stages automatically:
1. **Certifying HOL4 → Pancake translation (`hol2panTransLib.translate_kernel_module`):** synthesizes Pancake declarations, proves exact termination + concrete WCET theorems (`*_pan_wcet`), and proves target-independent reactive semantics (`*_pan_semantics_any` and `*_pan_semantics`).
2. **In-logic ARM64 compilation (`panCompileArm8Lib`):** evaluates CakeML's verified Pancake-to-ARM64 backend via `cv_trans`, proves static stack usage (`stack_max`) and `code_bytes <= 16,384`.
3. **Zero-C ELF composition (`panCompose` / `panBaremetalCompose`):** links the proved ARM64 assembly shim (`440 B` Linux or `340 B` bare-metal PL011 UART with `0` `svc #0`).
4. **Iron-Law gate certification (`scripts/iron_law.py`):** replays fresh `Holmake`, audits every theorem by exact kernel `Term.aconv` and `HYP = []` / `[DISK_THM]` / 4 standard `bool` axioms, verifies the theorem catalog byte-for-byte, and checks every byte of the ELF executable segment (`gap_bytes = 0`).

### Certified Translation Contract (`hol2panTransLib.translate_def`)

For each pure HOL4 definition `f_def` in the bounded subset, `hol2panTransLib.translate_def` generates `f_pan_body`, `f_pan_decl`, and an exact kernel-checked WCET + semantics theorem (`HYP = []`) with concrete tick numeral `K >= 1`:

```hol
⊢ ∀args s.
    s.clock ≥ K ∧ <param/code lookups> ⇒
    ∃s'.
      panSem$evaluate (f_pan_body, s) = (SOME (Return (to_val (f args))), s') ∧
      s'.clock ≥ s.clock - K ∧
      same_non_locals s' s
```

No `res ≠ SOME Error` or `s.clock = 0` escape hatches are permitted.

## Supported Bounded Zero-GC Fragment

- **Primitives & word widths:** `word8`, `word16`, `word32`, `word64`, `bool`, wrapping arithmetic (`+`, `-`, `*`, unary `-`), bitwise ops (`&&`, `||`, `⊕`, `~`), fixed shifts/rotates (`<<`, `>>>`, `>>`, `ROR`), signed/unsigned comparisons (`<`, `<=`, `>`, `>=`, `<₊`, `≤₊`, `>₊`, `≥₊`), `w2w`, `word_extract`.
- **Control & data:** `let` (including nested tuple destructuring), `if/then/else`, nested pairs, flat & nested single-constructor `Datatype` records (`<= 32` words), and defunctionalized nullary finite enums (`case` lowered to integer-tagged chains with zero closures).
- **Bounded zero-GC arenas (`compiler/hol2panArenaScript.sml`):** flat 16-word `btable` (8 `(key, value)` finality slots with `btab_empty`, `btab_lookup`, `btab_mem`, `btab_insert` and explicit `ArenaOk | ArenaDuplicate | CapacityFull`) and `bvec` (`bvec_empty`, `bvec_get`, `bvec_push`), with proved lookup/preservation/overflow theorems.
- **Bounded loops & tail recursion:** fixed-count `FUNPOW k` loops (`O(1)` code size via Pancake `While`) and fuel-indexed tail-recursive functions registered via `hol2panTransLib.register_tailrec_def` (auto-lowered to `hol2panV2Core$tailrec_while` → Pancake `While` with automatic loop-invariant proof discharge).
- **Fail-closed rejection (`Hol2PanReject`):** unbounded recursion, dynamic lists, closures, unbounded `:num` runtime values, recursive datatypes, and heap allocation are rejected cleanly with actionable errors.

## Measured Certified Binaries (9/9 `end_to_end=true`)

All 9 binaries below passed full fresh-replay `scripts/iron_law.py` certification (exact kernel `Term.aconv`, `∃ms0` non-vacuity witness, `gap_bytes = 0`, `code_bytes <= 16,384`, zero rogue `svc #0`) and live ARM64 / QEMU execution tests.

| Kernel | Mode | Target | Manual `*Prog` Lines | `code_bytes` | `shim_bytes` | `wcet_ticks` | `gap_bytes` | Live Test | Binary SHA-256 (prefix) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `examples/01_clamp16` | v1 | Linux ARM64 (16B frame) | 74 | 1,968 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `3282a198041247f2` |
| `examples/01_actuator_clamp` | v1 | Linux ARM64 (64B frame) | 93 | 4,472 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `3f5b729b5cfe3159` |
| `examples/01_actuator_clamp/baremetal` | v1 | **Zero-OS EL1h ARM64** (`0 svc #0`) | 93 | 4,472 B | 340 B | 1 | 0 | `BAREMETAL_QEMU_PASS` (`qemu-system-aarch64`) | `83bcbf1f4647940e` |
| `examples/02_guardrail_cap` | v1 | Linux ARM64 (64B frame) | 95 | 4,372 B | 440 B | 1 | 0 | `LIVE_ARM64_PASS` (Docker) | `48642c1b1c50cda1` |
| `examples/03_sha256_pow_tarpit` | v1 | Linux ARM64 (64B, 64-round SHA-256) | 113 | 10,180 B | 440 B | 321 | 0 | `LIVE_ARM64_PASS` (Docker) | `1e814ff3031dc7b2` |
| `examples/04_auto_clamp_guardrail` | **v2 auto** | Linux ARM64 (64B, enum + `word8`/`16`/`32`/`64`) | **0** | 5,444 B | 440 B | 5 | 0 | `V2_TARGET_A_PASS` (Docker) | `ddba87ab32cfed26` |
| `examples/04_auto_clamp_guardrail/baremetal` | **v2 auto** | **Zero-OS EL1h ARM64** (`0 svc #0`) | **0** | 5,444 B | 340 B | 5 | 0 | `V2_TARGET_A_QEMU_PASS` (`qemu-system-aarch64`) | `c09028e2af3a1ca3` |
| `examples/05_bounded_tx_arena` | **v2 auto** | Linux ARM64 (`btable` + tailrec `While`) | **0** | 8,864 B | 440 B | 37 | 0 | `V2_TARGET_B_1000_OPS_PASS` (Docker) | `50bc6c18b83f2cba` |
| `examples/06_auth_frame_cell` | **v2 auto** | Linux ARM64 (79B HMAC-SHA256 + `btable` + Kirchhoff) | **0** | 16,372 B | 440 B | 673 | 0 | `V2_TARGET_C_NEG_CTRL_PASS` (Docker) | `88874d4d768d23c3` |

Compared against full-runtime CakeML ARM64 binaries that embed the CakeML GC and runtime (`~127–230 KB` of machine code), `hol2pan v2` compiles a complete 79-byte authenticated cell (64-round FIPS 180-4 SHA-256 + RFC 2104 HMAC-SHA256 + replay-finality table + proved Kirchhoff balance conservation) into **`16,372 B`** (`~7.8x–14.0x` smaller, `stack_max = 230` words, zero GC, zero libc).

### Zero-OS Bare-Metal ARM64 Unikernels

Both `examples/01_actuator_clamp/baremetal` (`4,472 B` code) and auto-translated `examples/04_auto_clamp_guardrail/baremetal` (`5,444 B` code) execute directly from EL1h CPU reset (`PC = 0x40020000`) on `qemu-system-aarch64 -M virt` over PL011 UART0 MMIO (`0x09000000`) with `0` lines of Linux, `0` `svc #0` instructions in the entire ELF, and `340 B` of proved assembly shim.

## Verification & Negative-Control Evidence

- **v1 Theorem Catalog ([docs/THEOREM_CATALOG.md](docs/THEOREM_CATALOG.md)):** `34` owned theories, `418` definitions, `505` theorems, `0` hypotheses, `[DISK_THM]` oracles only, `[]` direct axioms, exact 4 `bool` axioms — verified byte-for-byte on all 5 v1 manifests.
- **v2 Full Theorem Catalog ([docs/THEOREM_CATALOG_V2.md](docs/THEOREM_CATALOG_V2.md)):** `49` owned theories (all 9 certified kernel roots + `hol2panV2Core` + `hol2panArena`), `745` definitions, `814` theorems, `0` hypotheses, `[DISK_THM]` oracles only, `[]` direct axioms, and the exact 4 foundational `bool` axioms (`BOOL_CASES_AX`, `ETA_AX`, `INFINITY_AX`, `SELECT_AX`) across the full transitive ancestry closure — verified byte-for-byte on all 4 v2 manifests.
- **v2 Live & Negative-Control Suite (`scripts/tests/test_hol2pan_v2.py`):** `6/6` passed:
  1. Target A (`04_auto_clamp_guardrail`): 14 stateful frames verified byte-for-byte identical on Linux ARM64 (Docker) and Zero-OS Bare-Metal EL1h (`qemu-system-aarch64`).
  2. Target B (`05_bounded_tx_arena`): `1,000/1,000` sequential frames exact on ARM64 (8 unique inserts, lookups, 200 duplicate replays, 700 `CapacityFull` overflows with 0 slot corruption, 70 auto-lowered tail-recursive `While` loop rounds).
  3. Target C (`06_auth_frame_cell`): valid credit/debit accepted, wrong `domain_id` (`err=1`), wrong `node_id` (`err=2`), V1 header/version downgrade (`err=3`), 1-bit MAC tamper at first & last bit (`err=4`), duplicate `tx_id` replay (`err=5`), `CapacityFull` (`err=6`), Kirchhoff balance conservation (`385 + 175 = 560`), and exact RFC 2104 HMAC-SHA256 match against Python `hmac`.
  4. Translator rejections: unbounded recursive function and `:word64 list` both rejected cleanly with `Hol2PanReject`.
  5. 1-bit `.text` ELF tamper on `06_auth_frame_cell` (even with forged `machine_bytes_hash.txt`) rejected by `iron_law.py` with `CODE_BYTE_MISMATCH`.
  6. Arbitrary `compiler_dir != compiler` in `GATE.manifest` rejected immediately by `iron_law.py` with `BAD_MANIFEST`.
- **Anti-Hardcoding Randomized Suite (`scripts/test_hol2pan_random.py`):** `10/10` freshly generated bounded HOL4 programs auto-translated, proved, compiled, certified `end_to_end=true`, and matched HOL4 `EVAL` bit-for-bit on live ARM64 execution.
- **v1 Gate Negative Controls (`scripts/tests/test_hol2pan_gate.py`):** `10/10` planted attacks rejected (`CHEAT_FOUND`, all 5 WCET escapes, shadowed spec constants via `Term.aconv`, 1-bit flipped ELF `.text`, rogue `svc #0`, oversized `16,388 B` GC leak, unsupported list type, `--skip-holmake`/C source, vacuous `F ⇒ compiled_slot_ok`, dead-code WCET decoy).

## Trust Boundary

The trusted computing base consists of:
1. HOL4 kernel (`stdknl`) and the 4 foundational `bool` axioms (`BOOL_CASES_AX`, `ETA_AX`, `INFINITY_AX`, `SELECT_AX`).
2. The formal ARMv8 L3 ISA model (`arm8Theory`), CakeML's `targetSem`, and the pinned specification files hashed in each example's `SPEC_HASHES.sha256`.
3. The gate scripts (`scripts/iron_law.py`, `scripts/hol_audit.sml`, `scripts/elf64_check.py`).

Every proof script, translator pass (`src/`, `compiler/`), compilation pass (`panCompileArm8Lib`), Linux/bare-metal shim proof (`targets/`), and generated kernel theorem is checked directly by the HOL4 kernel and verified by `Term.aconv` and byte-for-byte ELF checks.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
