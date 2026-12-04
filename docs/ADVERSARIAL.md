# Adversarial review

The correctness check compares a theorem about the body with a goal written at the consumer boundary. Type checking and a successful Holmake exit are each weaker evidence. A caller can use the general theorem only on states that meet its antecedent.

| Fault considered | Evidence and scope |
|---|---|
| Wrong word width | `unmasked_add_disagrees` evaluates a deliberate unmasked translation in the Pancake model. At input 255 it returns the word 256. The actual generated program returns the encoded byte 0. |
| Wrong source or body | The consumer checks the full conclusion by HOL alpha-equivalence. It rejects a certificate from another function and a substituted target. The separate producer mutation replaces a generated body with `Return (Const 1)` and keeps the original proof path. Its replay must fail at the binding check. |
| Vacuity or a hidden assumption | The consumer rejects an additional false antecedent and an added open hypothesis. `bump8_wrap` and the constructed sample states witness the flagship's lookup and clock premises. Generic helper users still must establish their individual lookups. |
| Incorrect declaration | `<function>_pan_entry` extracts the upstream `panLang$functions` entry for the generated declaration and proves its body and signature. |
| Missing or substituted helper | The packet example installs its generated decoder in a finite code map and proves the return value for all input bytes. Clearing the map yields Error. Replacing only the named decoder body in the expected theorem fails an independent full-statement comparison. |
| Name collision | Distinct source constants can have the same unqualified name. A test registers an identity helper, then asks to translate another theory's different function of that name. The translator rejects it before defining the second body. Another test rejects byte and pair specializations under one name. Cross-theory linking tests also reject a missing dependency, conflicting decoder entries, and a mismatched entry/certificate pair. |
| Unsupported shape, recursion, operation or premise | The tests submit dynamic lists, runtime fuel, unsupported recursion, a byte shift without a lowering rule, and an equation with an open hypothesis. Acceptance makes the test fail. |
| Axioms, oracles and proof shortcuts | The test enumerates the releaseAudit closure and, in backend mode, the releaseBackend closure and their declared axioms. It inspects oracle/direct-axiom tags on exported definitions and theorems in that closure. It inspects open hypotheses on project definitions and theorems. Metadata controls insert an unexpected oracle or extra axiom into the predicate's input. These controls do not establish the authenticity of arbitrary serialized inputs. |
| Memory and aliasing | The return rule preserves target memory, memory address sets and FFI. The release API takes value representations; its theorem supplies no pointer-to-record or external buffer layout. |
| Hardware and file identity | Earlier binaries, executable segments, model assumptions and execution observations have their own evidence. The source archive ships no executable. A file's digest alone gives no proof of its meaning. |

Run `make verify` for the HOL controls. Run `python3 tests/mutate_translation.py` for the independent source mutation. The latter requires a nonzero replay exit **and** the specific wrong-body diagnostic. Missing tools and generic build failures cause the mutation test to fail. [Audit theory](../tests/releaseAuditScript.sml) · [Mutation driver](../tests/mutate_translation.py)

## Development observations

An early model test failed after translation had produced a theorem. HOL's evaluator had not registered the freshly defined body for unfolding. The expected-value check rejected the unresolved evaluator expression. The example now registers the generated body before the independent evaluation. A project replay under host memory pressure also reached its first aggregate time limit. Its partial proofs were excluded from release results. The release runner allows the four project theories a separate aggregate budget and still fails on timeout.

These controls test specified failure modes. They do not prove all accepted call-table premises jointly reachable in arbitrary client code, all source specifications correct, or all possible producer mutations detectable.


The native mutation run printed the following lines and exited 0. This is the test harness exit. The mutated proof replay inside it failed as required.

```text
REJECTED_WRONG_EMITTED_BODY
certificate does not identify the emitted body and source: bump8
```

## Replay input consistency

A native development run exited 1 when a test theory began importing `packetHeader` while an older invocation was still building the previous example target. Its log reported that `packetHeaderTheory` was undeclared. The current driver fixes the selected stage list at startup and copies all source inputs before starting the first proof. It records the copied hashes. The failed run supplies no passing certificate or timing result.
