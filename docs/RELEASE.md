# Release review for 0.1.0-rc.1

**Hold public distribution.** This is a local, source-only candidate for technical and ownership review. The proposed public tag is v0.1.0. The archive contains the per-function HOL4 translator, its proof rules, and a worked compiler-stage example. The historical ELF programs have separate evidence and licensing scope.

## Gate record

| Gate | Verdict | Evidence and decision boundary |
|---|---|---|
| G0 · provenance, ownership, license | BLOCKED | Original license and required notices preserved. Authority for the selected source, employee or contractor rights, and the final license decision require owner confirmation. [Licensing](LICENSING.md) |
| G1 · standalone dependency closure | PASS | Source pins, direct SML dependencies, transitive HOL ancestors, setup scripts and package requirements are identified. The project includes its own examples, verifier and tests. [Extraction](PROVENANCE.md) · [Installation](INSTALL.md) |
| G2 · fresh environment | BLOCKED | A fresh public-source Linux bootstrap is under evaluation. Prior cached imports and a clean project build on prepared upstreams provide different evidence. |
| G3 · independent theorem replay | PASS | An independent reviewer rebuilt the four project theories from their sources and translated the examples against pinned upstreams. Another reviewer matched all seven closed certificates to fully specified expected terms. [Matrix](CLAIMS.md) |
| G4 · semantic and adversarial audit | PASS | HOL established the unmasked counterexample. An independent mutation of the actual producer exited at the required source/body binding check. The harness rejected the mutant with the designated diagnostic. [Controls](ADVERSARIAL.md) |
| G5 · reproducible examples | PASS | Seven single-function model checks produced matching native transcripts. The packet example constructs an installed helper and tests missing code. The optional entry returns 0 and compiles to three wordLang functions. [Examples](../examples/README.md) |
| G6 · documentation to theorem | PASS | The exact seven-statement table, full generated transcript, packet helper witness and compiler output distinguish logical return, compilation and execution. CI compares the printed public transcripts. [Contract](CONTRACT.md) |
| G7 · prior art and novelty | PASS | Independent reviewer compared primary research, public interfaces, and the pinned Pancake compiler and decompiler. The contribution statement makes no priority claim. [Related work](RELATED_WORK.md) |
| G8 · proprietary content and secrets | BLOCKED | A reviewer checked the preliminary 55-file archive against Git and scanned its history and contents. Final archive digest review remains open. [Provenance](PROVENANCE.md) |
| G9 · final independent release review | BLOCKED | Release approval requires resolution of all gates, approval of the archive digest, and a monitored private disclosure channel. |

## Local reproduction and packaging

Run `make verify` for the core, `make demo` to print the examples, and `make backend` for the compiler-stage example. Use `python3 tests/mutate_translation.py` for the separate broken producer. Compare the printed transcript with `examples/certificates.txt`. A clone with a committed tree can generate its source archive with `python3 scripts/source_archive.py`. The output is stored under `build/`. Its prefix is `hol2pan-0.1.0-rc.1/`. The script reads committed Git blobs, uses fixed tar metadata and zeros the gzip timestamp. Its output includes the source commit and SHA-256. For bitwise comparison use the same Python/zlib toolchain.

## Draft announcement for the formal methods community

> HOL2Pan translates a bounded fragment of HOL4 functions into Pancake abstract syntax and produces a HOL theorem for each generated body. The theorem names the source function and the body, states the required input and helper bindings, and bounds the semantic clock needed to return. The byte-increment example includes a wrong translation that drops the mask and returns 256 on input 255. The artifact includes the correct certificate, the counterexample, seven worked translations, pinned replay instructions, and an account of the conditions needed for downstream compilation. Run `make demo` to inspect the actual equations and evaluated terms.

This text is prepared for owner review. Publication requires an approved repository, tag, digest and disclosure channel.
