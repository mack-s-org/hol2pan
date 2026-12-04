# Release review for 0.1.0-rc.2

Public distribution remains on hold pending rights and license approval, a monitored disclosure route, and owner approval for the final digest.

RC2 repairs helper linking, final proof audits, and tagged packaging. Run `python3 scripts/source_archive.py --tag v0.1.0-rc.2` from the project checkout. The packager verifies the archive against the complete tagged tree. CI extracts that archive before building and replaying the proofs.

## Historical review for 0.1.0-rc.1

The table below records the initial RC1 assessment. A later internal review found incompatible helper specializations, an empty-archive packaging case, and documentation and backend audit gaps. It marked G4 and G6 failed and retained the publication hold. RC1 measurements and gate verdicts apply only to RC1.

**Hold public distribution.** This is a local, source-only candidate for technical and ownership review. The proposed public tag is v0.1.0. The archive contains the per-function HOL4 translator, its proof rules, and a worked compiler-stage example. The historical ELF programs have separate evidence and licensing scope.

## What this candidate establishes

| Question | Finding |
|---|---|
| What does HOL2Pan contribute? | It supplies 64-bit Pancake value encoders for the supported HOL types, synthesis rules for expressions, statements, calls and finite loops, and an SML translator that derives a return theorem with a sufficient semantic clock bound. The extraction adds an exact source/body check, a declaration lookup theorem, independent statement checks and reproducible examples. |
| What is the primary guarantee? | If the caller binds the encoded inputs, installs the required helper entries and supplies enough clock, the generated Pancake **body terminates** with the encoding of the named HOL function's result. Its final state preserves the fields in `same_non_locals`. The theorem identifies the target body constant. The declaration theorem identifies that same body in the function table. |
| Which guarantees come from upstream? | HOL4 provides the logic, kernel, words and proof infrastructure. CakeML supplies Pancake syntax, semantics and compiler definitions, together with conditional whole-program compiler theorems. Existing HOL-to-ML synthesis and HOL-to-assembly systems establish relevant prior art. No priority claim is required. |
| How far does the packaged compiler example go? | The two-declaration Pancake entry returns the encoded byte zero. Evaluating the public ARMv8-configured Pancake-to-wordLang pass gives three concrete functions. The package has no wordLang execution theorem for that result and supplies no machine executable. |
| What was run on a processor? | Historical ARM64 ELF files have separate model and file-identity evidence. The review observed a historical Linux ARM64 executable in a guest, and a historical EL1 program under software emulation and ARM64 hardware virtualization. Physical-board startup and UART behavior remain untested. |
| What does a user still trust? | The foundational HOL axioms, kernel, loaded theories, Poly/ML and host integrity. The selected HOL equation must express the intended requirement. Hardware claims would additionally require appropriate machine models, installation, resource and environment evidence. Physical timing, arbitrary recursion, pointer aliasing and a guarantee that the SML translator always finishes remain outside the per-function contract. |

The [formal contract](CONTRACT.md) gives the central rule and a generated theorem. The [claim-to-evidence matrix](CLAIMS.md) identifies source symbols, commands and premises. The [technical report](REPORT.md) describes the algorithm, termination, measurements and limitations. The [prior-art review](RELATED_WORK.md) credits the upstream methods and implementations.

## Source and intellectual property

The source history starts with selected content from HOL2Pan development commit `7762c1bc652b4fe4d0f8fa8eb558508ec3f3e0ed`. The extraction keeps the four supporting proof theories and the v2 function translator. File hashes preserve the connection to the originals. The repository has an independent history and a local verifier. The artifact contains no historical Git objects, binaries, proprietary verification or deployment services, or agent dependency. [Extraction and dependency closure](PROVENANCE.md)

Retain BSD-3-Clause if the rightsholders approve. It continues the predecessor's terms. The license file preserves its existing notice and the dependency inventory carries the upstream notices. Git authorship cannot resolve employer, contractor, or contributor rights. An authorized owner must clear the scope, license and archive digest and designate a monitored disclosure route before publication. [License comparison and IP audit](LICENSING.md) · [Upstream notices](../third_party/README.md) · [Disclosure](../SECURITY.md)

| Repository location | Contents |
|---|---|
| `src/`, `theories/` | Translator, representation checks and four HOL proof theories |
| `examples/`, `tests/` | Source definitions, generated theorem transcripts, compiler example, wrong translations and their rejection checks |
| `scripts/`, `third_party/` | Source bootstrap, replay, packaging, dependency pins and notices |
| `benchmarks/`, `docs/` | Reproducible measurements, raw data, formal contract, primary sources and release review |
| `.github/workflows/`, `Dockerfile`, `Makefile` | Fresh-environment verification and local entry points |
| Root metadata | License and notice, citation, contribution and security policies, and version history |

## Gate record

| Gate | Verdict | Evidence and decision boundary |
|---|---|---|
| G0 · provenance, ownership, license | BLOCKED | Original license and required notices preserved. Authority for the selected source, employee or contractor rights, and the final license decision require owner confirmation. [Licensing](LICENSING.md) |
| G1 · standalone dependency closure | PASS | Source pins, direct SML dependencies, transitive HOL ancestors, setup scripts and package requirements are identified. The project includes its own examples, verifier and tests. [Extraction](PROVENANCE.md) · [Installation](INSTALL.md) |
| G2 · fresh environment | PASS | Ubuntu ARM64 built Poly/ML, HOL4 and the required CakeML theories from pinned public sources. The offline archive replay exited 0 in 199 seconds. Three transcripts matched the native run byte for byte. [Environment and raw results](../benchmarks/README.md) |
| G3 · independent theorem replay | PASS | An independent reviewer rebuilt the four project theories from their sources and translated the examples against pinned upstreams. Another reviewer matched the seven scalar certificates and the packet caller to fully specified expected terms. Native and freshly bootstrapped Linux runs also checked the same 127-theory packet ancestry. [Matrix](CLAIMS.md) |
| G4 · semantic and adversarial audit | PASS | HOL established the unmasked counterexample. An independent mutation of the actual producer exited at the required source/body binding check. The harness rejected the mutant with the designated diagnostic. [Controls](ADVERSARIAL.md) |
| G5 · reproducible examples | PASS | Seven single-function model checks produced matching macOS and Linux transcripts. The packet example constructs an installed helper and tests missing code. The optional entry returns 0 and compiles to three wordLang functions. [Examples](../examples/README.md) |
| G6 · documentation to theorem | PASS | The exact seven-statement table, full generated transcript, packet helper witness and compiler output distinguish logical return, compilation and execution. CI compares the printed public transcripts. [Contract](CONTRACT.md) |
| G7 · prior art and novelty | PASS | Independent reviewer compared primary research, public interfaces, and the pinned Pancake compiler and decompiler. The contribution statement makes no priority claim. [Related work](RELATED_WORK.md) |
| G8 · proprietary content and secrets | PASS | Independent reviewers compared archive contents with Git blobs and modes and scanned reachable history, file paths and text. The digest-specific receipt records the final comparison and residual limits. [Provenance](PROVENANCE.md) |
| G9 · final independent release review | BLOCKED | Independent technical reviewers examined the proof artifacts and source archive. Public disposition still requires ownership and license approval, a monitored disclosure route and authorization for the reviewed digest. |

## Local reproduction and packaging

Run `make verify` for the core, `make demo` to print the examples, and `make backend` for the compiler-stage example. Use `python3 tests/mutate_translation.py` for the separate broken producer. Compare the printed transcript with `examples/certificates.txt`. A clone with a committed tree can generate its source archive with `python3 scripts/source_archive.py`. The output is stored under `build/`. Its prefix is `hol2pan-0.1.0-rc.1/`. The script reads committed Git blobs, uses fixed tar metadata and zeros the gzip timestamp. Its output includes the source commit and SHA-256. For bitwise comparison use the same Python/zlib toolchain.

The GitHub Actions workflow is prepared for a fresh hosted runner. The hosted workflow has no run record. The release preparation took place locally. Physical-board execution and throughput measurements of a new release binary have no recorded exit codes. The [measurement log](../benchmarks/README.md) records timings from actual runs and identifies the source used. The private final review receipt beside the archive supplies the source commit, archive digest and package checks.

## Draft announcement for the formal methods community

> HOL2Pan translates a bounded fragment of HOL4 functions into Pancake abstract syntax and produces a HOL theorem for each generated body. The theorem names the source function and the body, states the required input and helper bindings, and bounds the semantic clock needed to return. The byte-increment example includes a wrong translation that drops the mask and returns 256 on input 255. The artifact includes the correct certificate, the counterexample, seven scalar translations, a two-byte packet-field example and pinned replay instructions. A separate example computes the first compiler stage into wordLang. Run `make demo` to inspect the actual equations and evaluated terms.

This text is prepared for owner review. Publication requires an approved repository, tag, digest and disclosure channel.
