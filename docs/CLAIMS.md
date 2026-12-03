# Claim-to-evidence matrix

Run the commands below from the root of the candidate with the pinned dependencies. `make verify` replays the release examples and tests. `make demo` prints HOL objects for inspection. The [formal contract](CONTRACT.md) explains the premises. A rule in a source file establishes a logical implication after replay. A claim about a particular generated body also requires the instantiated theorem for that body.

## Candidate

| Claim | Exact HOL evidence and implementation | Reproduction / inspection |
| --- | --- | --- |
| The function body returns the encoded source application under its input, code and clock premises. | `hol2panCore$prog_return_body`, `prog_evals_def`, `exp_evals_def`, `same_non_locals_def`. The string `pan_wcet` names the saved result in `translate_def`. | `make verify`, then `make demo`. Match the generated body constant and source constant in each theorem to its two definitions. [Rule and judgments](../theories/hol2panCoreScript.sml) · [Generator](../src/hol2panTransLib.sml) |
| The generated function declaration exposes the certified body under its emitted name, parameter list and return shape. | `<function>_pan_entry` is an equation for `panLang$functions` on a singleton declaration list. The generator proves it using the concrete declaration definition. | `make demo`. Match the body in the entry equation to the one in `<function>_pan_wcet`. [Generator](../src/hol2panTransLib.sml) |
| The bound suffices for termination in the Pancake body semantics. | The existential `s'` and successful `Return` in `prog_return_body`, with the quantified concrete bound in each generated theorem. `prog_if_rule` takes the maximum of branch bounds. `prog_weaken_wcet` explicitly permits larger bounds. | `make demo`. Compare the clock premise and final clock inequality in each certificate. [Clock rules](../theories/hol2panCoreScript.sml) |
| 8-bit addition wraps modulo 256 on a reachable target state. | `releaseExamples$bump8_def`, `bump8_pan_body_def`, `bump8_pan_wcet`, `bump8_state_def`, `bump8_wrap`. The last theorem fixes fuel and locals for input 255 and concludes return of encoded 0, with arbitrary background state. | `make verify` and `make demo`. [Example and witness](../examples/releaseExamplesScript.sml) |
| Word comparison and a conditional return a minimum in unsigned 64-bit order. | `releaseExamples$choose_word_def`, `choose_word_pan_wcet`; underlying `hol2panCore$exp_cmp_w64`, `prog_if_rule`. | `make demo`. Inspect the unsigned comparison in the definition and the generated `If`. [Example](../examples/releaseExamplesScript.sml) · [Rules](../theories/hol2panCoreScript.sml) |
| Concrete iteration produces a loop body with a checked bound. | `releaseExamples$iterate4_def`, `iterate4_pan_wcet`, `iterate16_def`, `iterate16_pan_wcet`; `hol2panLoop$prog_while_funpow`, `while_funpow_aux`. The count must fit the 64-bit counter. | `make demo`. Inspect both the AST and the numeral in the theorem. [Example](../examples/releaseExamplesScript.sml) · [Loop rule](../theories/hol2panLoopScript.sml) |
| Two input bytes can be assembled into one big-endian word. | `releaseExamples$read_be16_def`, `read_be16_pan_wcet`; `hol2panV2Core$exp_w16_ops`, `exp_shift_w16`. The bytes are two local values. No buffer address or hardware read appears in this theorem. | `make demo`. Inspect `read_be16_pan_body_def` and the input encoding for each byte. [Example](../examples/releaseExamplesScript.sml) · [Word rules](../theories/hol2panV2CoreScript.sml) |
| A generated VLAN field extractor can call an installed, separately translated two-byte decoder. | `packetHeader$vlan_identifier_def`, `read_be16_pan_entry`, `vlan_identifier_pan_wcet`. The construction `vlan_state_def` installs the generated helper with `panLang$functions`. `decoder_installed` proves the exact lookup. `vlan_identifier_returns` proves the model return for every pair of bytes in that state. | `make verify`. Inspect the emitted helper name, parameter list, body and return shape in `build/packet-header.txt`. [Source, construction and proof](../examples/packetHeaderScript.sml) |
| With input bytes `BF FF`, the generated caller returns the raw low 12 bits. Removing the helper makes the same body signal an error. | `packetHeader$tagged_boundary`, `tagged_model_evaluation`, `missing_decoder_evaluation`. The last two are direct HOL evaluations of the AST in a state with three ticks. Only the code map changes. | `make verify`. Compare the two model results in `build/packet-header.txt`. The result describes field extraction from two byte values. [Executable checks](../examples/packetHeaderScript.sml) |
| A specific fuel-recursive program is equivalent to a bounded loop. | `releaseExamples$count_until_def`, `count_until_eq_tailrec_while`, `advance_def`, `advance_pan_wcet`; `hol2panV2Core$tailrec_while_def`, `prog_tailrec_while_rule`. | `make verify`, then `make demo`. The function passed to the translator fixes fuel at 4. [Example](../examples/releaseExamplesScript.sml) · [Inductive rule](../theories/hol2panV2CoreScript.sml) |
| The input expression may be a bare variable. | `releaseExamples$identity_word_def`, `identity_word_pan_wcet`. The result must reference the named identity function and the body must use the supplied local. | `make demo`. [Identity example](../examples/releaseExamplesScript.sml) |
| A fixed table and vector have logical lookup and capacity properties. | `hol2panArena$btab_insert_def`, `btab_lookup_def`, `btab_props`, `btab_mem_iff_lookup`, `bvec_get_def`, `bvec_push_def`, `bvec_props`. Read the zero-key and full-capacity cases before use. | `make verify`. Inspect the statements and definitions in the [arena theory](../theories/hol2panArenaScript.sml). |
| Source and generated-program scope is restricted. | `check_v2_type`, `check_v2_return_type`, `check_v2_term`, `check_v2_def`, `trans_pure_v2` and `trans_prog_v2`. These are ML routines. Their completeness is outside the formal contract. | `make verify`. Consult the width-by-operator matrix and rejected forms in the [contract](CONTRACT.md). [Implementation](../src/hol2panTransLib.sml) |
| The return theorem leaves target memory and FFI state intact. | `hol2panCore$same_non_locals_def` identifies the fields compared in `<function>_pan_wcet`. | `make demo`, then inspect the [predicate](../theories/hol2panCoreScript.sml). Intermediate memory history, physical layout, throughput, and physical timing have no corresponding per-function theorem. |
| The optional compiler example installs a generated declaration and calls it from a fixed `main`. | `releaseBackend$byte_program_def`, `main_decl_def`, `entry_result_def`, `entry_returns_bump8`. The latter relates the installed call with fuel 3 and fixed input 255 to the source result. | `make backend`. Inspect the entry and generated declaration in [the compiler example](../examples/backend/releaseBackendScript.sml). |
| The first compiler stage computes a wordLang output for that same closed declaration list. | `releaseBackend$byte_program_to_word` is an equality obtained by HOL evaluation of `pan_to_word$compile_prog asm$ARMv8 byte_program`. The script checks the number of resulting functions. This equation describes compiler output, without a corresponding wordLang execution assertion. | `make backend`. Inspect the equality in [the compiler example](../examples/backend/releaseBackendScript.sml) and in its generated output. |

No universal HOL theorem here quantifies over an execution of the SML translator. The logical evidence is a collection of generic inference rules and a certificate for each successful translation. Project-specific correctness functions, a general-purpose memory language, and deployment on arbitrary processors are outside the candidate contract.

### Independent conclusion check

A reviewer reconstructed the seven complete expected HOL terms from the schema in the contract and the values in this table. The reviewer used `DB.fetch "releaseExamples" (name ^ "_pan_wcet")` and compared `concl` to each independently constructed term with `Term.aconv`. The output for all seven comparisons was true. Each theorem had zero open hypotheses, zero direct axiom tags and the disk-import tag. The prepared development build used translator SHA-256 `8f8a5db22721759ca02d272eef7d38c05611b9aba8b8ccff4545ff48ad22c9ad` and example-source SHA-256 `d19474dd1c99cc44625ea4af4a5b2bced8a0a710ff165bb98432932b414bbecd`. The shipped checker repeats the same comparisons against freshly generated products.

| Source function | Input local and encoder, in order | Return encoder | Required ticks |
| --- | --- | --- | ---: |
| `bump8` | `p0_x:w8_v` | `w8_v` | 1 |
| `choose_word` | `p0_x:w64_v`, `p1_limit:w64_v` | `w64_v` | 1 |
| `iterate4` | `p0_x:w64_v` | `w64_v` | 5 |
| `iterate16` | `p0_x:w64_v` | `w64_v` | 17 |
| `read_be16` | `p0_hi:w8_v`, `p1_lo:w8_v` | `w16_v` | 1 |
| `advance` | `p0_x:w64_v` | `w64_v` | 5 |
| `identity_word` | `p0_x:w64_v` | `w64_v` | 1 |

Run `make verify` for the mechanical seven-term comparison in [releaseAuditScript.sml](../tests/releaseAuditScript.sml). Its negative control alters only the expected iteration bound. Run `make demo` to inspect each equation in `build/demo.txt`. The expected body name for a row `f` is `releaseExamples$f_pan_body`, and the return expression names `releaseExamples$f`. The antecedent has no helper lookup in these seven examples. Each conclusion has both the residual clock lower bound and `same_non_locals`. The checked import included 295 theories in the ancestry including the root, and only the four standard `bool` axioms. The reviewer checked the tags of every exported definition and theorem in this ancestry. This count describes the prepared upstream heap used for that inspection. The clean build may load a smaller dependency closure.

The reviewer also built `packetHeaderTheory.uo` with the candidate translator (SHA-256 `af11720016980f74f95e330e8eaf5439cf79ed57239737c554c4b05ac2a043af`) and imported that theory in a separate HOL process. The full expected caller theorem matched with `Term.aconv`. Replacing the certified helper body with its same-named constant from the other theory failed the comparison. The shipped consumer repeats both checks. [Exact caller goal and negative control](../tests/releaseAuditScript.sml)

### Independent compiler check

A second reviewer reproved `releaseBackend$entry_returns_bump8` from its definition with a fresh invocation of HOL. The reviewer evaluated the public compiler on the exact installed declarations, compared the full result with `byte_program_to_word`, and obtained function IDs 70, 71 and 72. Deleting the entry gave the empty list. The independently printed transcript was 796 bytes with SHA-256 `2c505912063d11cb7e2add6a9c24588bcaf7687a516af91f9cbd30f0095e530a`. Run `make backend` and `cmp build/backend.txt examples/backend/expected.txt`. [Proof and compiler expressions](../examples/backend/releaseBackendScript.sml)

The prepared native import of `releaseBackend` had 309 ancestor theories including the root and 35,853 exported theorem and definition entries. Inspection found the four documented HOL axioms, zero unexpected oracle tags and zero direct axiom tags on those exported entries. To repeat the database inspection, prepare the native dependencies including `pan_to_word`. The following Linux commands retain the local objects for interactive inspection. Use `gtimeout` on macOS. The last command starts HOL and reads the backend Holmakefile.

```sh
(cd theories && timeout 3600 Holmake --qof -j 1 --no_prereqs --no_preexecs --no-cache hol2panArenaTheory.uo)
(cd src && timeout 900 Holmake --qof -j 1 --no_prereqs --no_preexecs --no-cache hol2panTransLib.uo)
(cd examples && timeout 900 Holmake --qof -j 1 --no_prereqs --no_preexecs --no-cache packetHeaderTheory.uo)
(cd examples/backend && timeout 900 Holmake --qof -j 1 --no_prereqs --no_preexecs --no-cache releaseBackendTheory.uo)
(cd examples/backend && "$HOLDIR/bin/hol")
```

Enter these queries in that HOL session.

```sml
val _ = load "releaseBackendTheory";
val roots = Lib.mk_set ("releaseBackend" :: Theory.ancestry "releaseBackend");
val facts = List.concat (map (fn t => DB.theorems t @ DB.definitions t) roots);
val counts = (length roots, length facts);
val axioms = List.concat (map (fn t => map (fn (n,_) => t ^ "." ^ n) (DB.axioms t)) roots);
val unexpected = List.filter (fn (_,th) =>
    let val (oracles, direct) = Tag.dest_tag (Thm.tag th)
    in not (null direct andalso List.all (fn s => s = "DISK_THM") oracles) end) facts;
```

Different upstream heaps can load different closures. A disk-import tag records how HOL loaded a fact. The fresh source build provides separate evidence for the provenance of those files.

## Predecessor inventory

Historical source identifiers refer to HOL2Pan commit `7762c1bc652b4fe4d0f8fa8eb558508ec3f3e0ed`. These artifacts provide context for the compiler path. Their assembly shims, file gates, ELF files, cached theories, orchestration, and application sources are outside the candidate. A candidate clone does not need access to the predecessor. No candidate claim depends on its availability.

The predecessor contains two function generators. Version 1 accepts monomorphic `word8`, `word64`, Booleans, products and acyclic single-constructor records. The actual dispatcher has modular add, subtract, multiply, bitwise operations, equality and unsigned comparisons at both widths. The 64-bit cases also have unary negation, signed comparisons and constant shifts/rotate below 64. Width conversions go between bytes and 64-bit words. Its slice rule extracts a byte from a 64-bit input. It lowers supported `let`, `if`, record operations, earlier helpers and fixed-count `FUNPOW`. Its source checker rejects recursion, lists, options, closures and polymorphic value types. The source of this judgment is `src/hol2panCheck.sml:check_def`, `src/hol2panExp.sml:trans_pure` and `src/hol2panProg.sml:pan_translate` at the named revision. Version 2 extends the proof rules and changes the ML entry point; its width-specific cases are in [the contract](CONTRACT.md). Version 1's API and example-specific frame integrations are not shipped in the candidate.

| Historical example directory under `examples/` | Generation | Model theorem and its separate initial-state witness |
| --- | --- | --- |
| `01_clamp16` | v1 translated step in a hand-assembled 16-byte frame program | `pan_clamp16Kernel.{clamp16_kernel_correct,clamp16_kernel_nonvacuous}` |
| `01_actuator_clamp` | v1 translated step with 64-byte frame integration | `pan_actuatorKernel.{actuator_kernel_correct,actuator_kernel_nonvacuous}` |
| `01_actuator_clamp/baremetal` | Same computation with EL1/UART model | `pan_actuatorBaremetalKernel.{actuator_bm_kernel_correct,actuator_bm_kernel_nonvacuous}` |
| `02_guardrail_cap` | v1 translated step with frame integration | `pan_guardrailKernel.{guardrail_kernel_correct,guardrail_kernel_nonvacuous}` |
| `03_sha256_pow_tarpit` | v1 translated helpers and step with frame integration | `pan_powTarpitKernel.{pow_tarpit_kernel_correct,pow_tarpit_kernel_nonvacuous}` |
| `04_auto_clamp_guardrail` | v2 module generator, Linux frame model | `pan_autoclampKernel.{autoclamp_kernel_correct,autoclamp_kernel_nonvacuous}` |
| `04_auto_clamp_guardrail/baremetal` | Same v2 computation with EL1/UART model | `pan_autoclampBaremetalKernel.{autoclamp_bm_kernel_correct,autoclamp_bm_kernel_nonvacuous}` |
| `05_bounded_tx_arena` | v2 module generator, fixed table and bounded loop | `pan_txarenaKernel.{txarena_kernel_correct,txarena_kernel_nonvacuous}` |
| `06_auth_frame_cell` | v2 module generator, application-specific frame processing | `pan_authcellKernel.{authcell_kernel_correct,authcell_kernel_nonvacuous}` |

For each row, the source is `<directory>/hol4/<theory>Script.sml`. Each Linux program also has adjacent `*SpecScript.sml`, `*ProgScript.sml`, and `*CompileScript.sml` files. For an authorized checkout of that revision, use `git show 7762c1bc:examples/04_auto_clamp_guardrail/hol4/pan_autoclampKernelScript.sml` and substitute the other listed paths. The comparisons and guest execution commands below identify the evidence independently of the predecessor’s release tooling.

### What these machine results mean

* The predecessor's v1 `src/hol2panLib.sml` produces individual function bodies. The four Linux v1 examples assemble the surrounding frame program and supply a program-level proof. V2's `compiler/hol2panTransLib.sml` adds a 64-byte module builder after its per-function translator. The standalone library contains the per-function interface.
* `pan_autoclampCompile$autoclamp_compiled_slot_ok` identifies the program, ARM configuration and code/data constants. The proof uses the in-logic compiler output and checks resource bounds. `panCompileLift$pan_compile_exact_slot` uses upstream `pan_to_targetProof$pan_to_target_compile_semantics`. Among its premises are a successful compiler result with `smax < 32000`, program well-formedness, FFI names, initialized memory, permitted interference and successful declaration semantics. Inspect the corresponding `*Script.sml` files in `targets/linux_arm64/hol4/`. [Pinned upstream theorem](https://github.com/CakeML/cakeml/blob/cd9155694c16831373ab695a670794f23282ed62/pancake/proofs/pan_to_targetProofScript.sml#L1285)
* `autoclamp_kernel_correct` starts with loaded code, data and shim. Under no-error Linux syscall relations there exists a zero-exit run with exact prescribed bytes. Completed runs under the broader read/write model produce an output prefix. A separate clause requires valid FFI and installation interference. `autoclamp_kernel_nonvacuous` exhibits a loaded model state. This witness cannot establish that a given operating system loaded a specific executable accordingly, or that each possible implementation satisfies the interference premise.
* `autoclamp_bm_kernel_correct` uses `pan_bm_loaded` and `uart_step_rel` from `targets/baremetal_arm64/hol4/panBaremetalSpecScript.sml`. Finite output traces are prefixes. For a finite list of complete 64-byte inputs, a run reaches the specified output and waiting state. Universal device liveness and arbitrary hardware UART implementations are outside the statement.
* A separate reviewer opened the cached HOL databases of all nine roots. The 18 root correctness/witness theorems had zero open hypotheses and only the `DISK_THM` import tag. Over the union of 478 theories, all exported definitions/theorems had only allowed oracle tags and zero direct axiom tags. Theory axiom declarations were exactly `bool.BOOL_CASES_AX`, `bool.ETA_AX`, `bool.INFINITY_AX`, and `bool.SELECT_AX`. This was a cached import, not a reconstruction of the 478 theories from source. For each root in a prepared predecessor checkout, open `hol` in its theory directory, load `<theory>Theory`, and inspect `DB.theorems`, `Thm.hyp`, `Tag.dest_tag o Thm.tag`, `Theory.ancestry` and `DB.axioms`.

### Historical ELF comparison

The reviewer independently decoded the compiler byte list and the 32-bit shim word list from the cached HOL definitions. In every ELF below both byte sequences matched the indicated read/execute `PT_LOAD` segment at the addresses specified in `PAN_CAKE_MAIN_def` and `PAN_SHIM_BASE_def` (Linux) or `BM_CAKE_MAIN_def` and `BM_SHIM_BASE_def` (EL1). The comparison covered these two regions. The entry veneers, data, padding, page mapping, and loader behavior still require separate evidence. Two direct HOL export methods timed out under concurrent load. The measured comparison used HOL4's serialized term format; it was independent of the predecessor's binary gate.

| Historical artifact | Compiled bytes | Shim bytes | Whole ELF SHA-256 |
| --- | ---: | ---: | --- |
| Clamp16, Linux | 1968 | 440 | `3282a198041247f22ab62e9fa922edfe37e0ac36f79a4d356d47f618086ef1c3` |
| Actuator, Linux | 4472 | 440 | `3f5b729b5cfe315902dda6480e88636f8602a7d4fad847c90d0670f2ac6f698e` |
| Actuator, EL1 | 4472 | 340 | `83bcbf1f4647940e16e8238d32a05578abcd29e52d972bc721803997d2fa97e3` |
| Guardrail, Linux | 4372 | 440 | `48642c1b1c50cda1200ec4a59b154c0ff14de0c7ecd301a8110ee808d3c94bb4` |
| SHA iteration, Linux | 10180 | 440 | `1e814ff3031dc7b2d685c028b02df73d8988d292aeb0b5f07ba504e5696f453d` |
| Auto-clamp, Linux | 5444 | 440 | `ddba87ab32cfed2608fef6b454495e2015e143f1e3727aeb1813ddedb74bc356` |
| Auto-clamp, EL1 | 5444 | 340 | `c09028e2af3a1ca39b0a424503efbc1f31f3cb76782058cf7ba404e29599a534` |
| Bounded table, Linux | 8864 | 440 | `50bc6c18b83f2cba8b937cf4cca6339ff14f4a8244cc8178b58490dc630a295e` |
| Auth frame, Linux | 16372 | 440 | `88874d4d768d23c3c81ab745c5313e2fdb8386a2c4b3085606610972462c72c2` |

For each row, compare the two regions directly. Obtain the `<prefix>code_def` equation from the listed compile theory. Decode its `cv_type$to_list cv_type$to_word` applied to the concrete CV list. Read `pan_shim16_words_def`, `pan_shim64_words_def`, or `pan_baremetal_shim_words_def` as applicable and pack the words little-endian. For each virtual address, select the executable load segment containing the whole range and compare at file offset `p_offset + address − p_vaddr`. Use `shasum -a 256 <elf>` to identify the file used in that check.

### Execution evidence

The reviewer ran the cached **v1** bare-metal actuator ELF under QEMU 11.1.3. Eight successive frame replies matched the predecessor's separate Python oracle. The measured command exited 0 in the original checkout:

```sh
python3 -B scripts/test_baremetal_qemu.py \
  --elf examples/01_actuator_clamp/baremetal/build/actuator_baremetal.elf
```

The reviewer also ran a single **v2** input against the cached auto-clamp ELF (SHA-256 `c09028e2af3a1ca39b0a424503efbc1f31f3cb76782058cf7ba404e29599a534`). The clamp command 500 with bounds 0 and 80 returned 80 and echoed nonce 4660. The output was 64 bytes. QEMU software translation (`-accel tcg -cpu cortex-a53`) and Apple ARM64 hardware virtualization (`-accel hvf -cpu host`) both produced the expected bytes. The latter used the host processor with virtual memory and a modeled UART. No observation on a physical development board or in an unvirtualized Linux process was made in this review.

With the indicated predecessor ELF available, use this smoke test. Omit buffering shells and compare the entire reply. A failed startup or UART timeout fails the test.

```python
# Run in the predecessor checkout using Python 3 and qemu-system-aarch64.
import hashlib
import os
import select
import struct
import subprocess
from pathlib import Path

elf = Path("examples/04_auto_clamp_guardrail/baremetal/build/autoclamp-baremetal.elf")
assert hashlib.sha256(elf.read_bytes()).hexdigest() == (
    "c09028e2af3a1ca39b0a424503efbc1f31f3cb76782058cf7ba404e29599a534")
for accel, cpu in [("tcg", "cortex-a53"), ("hvf", "host")]:
    # The hvf invocation requires an ARM Mac with Hypervisor.framework.
    argv = ["qemu-system-aarch64", "-machine", "virt", "-accel", accel, "-cpu", cpu,
            "-nic", "none", "-nographic", "-monitor", "none", "-serial", "stdio",
            "-kernel", str(elf)]
    p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        p.stdin.write(struct.pack("<8Q", 0, 500, 0, 80, 0, 0, 0, 4660))
        p.stdin.flush()
        reply = bytearray()
        while len(reply) < 64:
            if not select.select([p.stdout], [], [], 8)[0]:
                raise TimeoutError("UART read")
            chunk = os.read(p.stdout.fileno(), 64 - len(reply))
            if not chunk:
                raise EOFError("UART closed")
            reply.extend(chunk)
        assert struct.unpack("<8Q", reply) == (0, 80, 0, 0, 0, 1, 0, 4660)
    finally:
        p.terminate()
        p.wait(timeout=5)
```

The reviewers also executed the historical **v2 Linux auto-clamp ELF** in an offline ARM64 Linux guest on an Apple ARM64 host. The ELF hash was `ddba87ab32cfed2608fef6b454495e2015e143f1e3727aeb1813ddedb74bc356`. The process exited 0. Both 64-byte responses matched the expected words, including the consecutive nonces and state change. The guest used the Linux/ARM64 member of the Alpine index identified below. This observation covers those inputs in that guest. A Docker platform selector alone cannot distinguish native instructions, virtualization and instruction-set emulation.

```python
# Run in the predecessor checkout with the indicated executable available.
import hashlib
import struct
import subprocess
from pathlib import Path

elf = Path("examples/04_auto_clamp_guardrail/build/autoclamp-arm64").resolve()
assert hashlib.sha256(elf.read_bytes()).hexdigest() == (
    "ddba87ab32cfed2608fef6b454495e2015e143f1e3727aeb1813ddedb74bc356")
image = "alpine@sha256:f59abe656b692d901e184be3445e084786602108599d2a51d229c0f5a48c71bf"
frames = [(1, 0, 0, 0, 5, 7, 0, 101), (1, 0, 0, 0, 3, 7, 0, 102)]
expected = [(0, 0, 5, 0, 1, 1, 0, 101), (1, 0, 5, 0, 1, 2, 0, 102)]
proc = subprocess.run(
    ["docker", "run", "--rm", "-i", "--network=none", "--platform=linux/arm64",
     "--mount", f"type=bind,source={elf},target=/program,readonly", image, "/program"],
    input=b"".join(struct.pack("<8Q", *frame) for frame in frames),
    stdout=subprocess.PIPE, timeout=60, check=True)
assert list(struct.iter_unpack("<8Q", proc.stdout)) == expected
```

These executions concern historical artifacts. The standalone demonstration executes its generated functions in Pancake semantics. Its optional compiler example evaluates a further compiler stage into wordLang.
