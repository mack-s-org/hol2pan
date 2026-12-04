# HOL2Pan

HOL2Pan translates a bounded fragment of HOL4 functions into Pancake abstract syntax. For each successful translation it builds a HOL theorem that names the input function and the generated body. This lets a reviewer check which mathematical function a particular imperative program implements.

**0.1.0-rc.2 is a private source candidate.** Its proposed public version is v0.1.0. Ownership and publication approval are open.

## A byte increment

```sml
Definition bump8_def:
  bump8 (x:word8) = x + 1w
End

val result = hol2panTransLib.translate_def bump8_def;
```

The generated body adds the input to one in a 64-bit target word and masks the sum with 255. The theorem covers all 256 inputs. It requires the caller to supply one semantic tick and to bind the local named `p0_x` to the encoded input. The evaluator then returns the encoded byte `bump8 x`. It preserves non-local state. For input 255 the returned byte is 0. Removing the mask gives 256 on this input. The test theory checks that specific discrepancy. [Example source](examples/releaseExamplesScript.sml) · [Test theory](tests/releaseAuditScript.sml)

With the pinned tools installed, run either command from this directory.

```sh
make verify
make demo
```

The demo prints each source equation, generated AST, declaration, certificate and sample model evaluation. Successful replay ends with `HOL2PAN_REPLAY_OK`. The seven scalar examples are also in `build/demo.txt`. The packet-header example writes its installed-helper certificate and missing-code control to `build/packet-header.txt`. A tool, proof, model or audit failure gives a nonzero exit status. From a clean machine with Docker, build the toolchain and replay with:

```sh
docker build -t hol2pan-review .
docker run --rm --network=none hol2pan-review make demo
```

Inspect the [complete theorem transcript](examples/certificates.txt), [installation procedure](docs/INSTALL.md) and [example guide](examples/README.md).

The RC1 private review reproduced the three example transcripts byte for byte on macOS ARM64 and in an offline Ubuntu ARM64 container. The Linux proof replay took 199 seconds after building the pinned toolchain from source. [Measurements and environment](benchmarks/README.md) · [Release gates](docs/RELEASE.md)

## What the proof covers

For sufficient clock, correctly encoded locals and any required helper code, the generated body returns the source function's encoded result. Each theorem gives a concrete upper bound on semantic ticks. Conditional termination in this model is stronger than a statement about values returned *if* the program terminates. The bound gives no physical timing estimate. The central inference rule is `hol2panCore$prog_return_body`. Its statement, the actual per-example theorems, and the proof obligations have separate records. [Formal contract](docs/CONTRACT.md) · [Claim-to-evidence matrix](docs/CLAIMS.md)

```mermaid
flowchart LR
  H["HOL4 defining equation"] -->|"per-function evaluation theorem"| P["Pancake body and declaration"]
  P -->|"byte example: install a main that calls bump8"| E["Two-declaration Pancake entry program"]
  E -->|"evaluate public compiler pass"| I["wordLang functions"]
  P -. "general caller must supply entry and state" .-> W["Whole-program premises"]
  W -->|"upstream theorem, under its premises"| M["Target machine semantics"]
  M -. "loader, environment and hardware fidelity" .-> X["Observed execution"]
```

Solid edges denote formal relationships. Dashed edges require further evidence for a particular program and environment. Pancake and its compiler belong to the CakeML ecosystem. Forge supplied the development setting. The candidate builds from the source here and public upstream dependencies. Run `make backend` to inspect the byte example in the public compiler. Earlier frame programs had separate whole-machine proofs and execution results. [Compiler premises and predecessor evidence](docs/CLAIMS.md) · [Upstream inventory](third_party/README.md)

## Fragment and limits

The translator supports fixed-width words, Booleans, products, flat representable records, nullary enums, conditionals, local bindings and registered pure helpers. It has rules for fixed-count iteration and a particular fuel-decreasing recursion schema. Operations vary by width. The return encoding must fit 32 target words. Runtime natural numbers, dynamic lists, pointer effects and arbitrary recursion have no supported translation. [Width-by-operation table](docs/CONTRACT.md)

The proof checker, its foundational HOL axioms, Poly/ML and the integrity of the loaded theories underlie replay. Trust in a real machine also requires the model to describe that machine. SML generation can fail or select an unintended specification. A reviewer can inspect the complete certificate, its hypotheses, the encoded return value and the emitted declaration. No agent or paid service participates in verification.

## Read the artifact

| Audience | Starting point |
|---|---|
| Formal methods researchers | [Technical report](docs/REPORT.md), [formal contract](docs/CONTRACT.md), [prior art](docs/RELATED_WORK.md) |
| Systems programmers | [Installation](docs/INSTALL.md), [worked examples](examples/README.md), [compiler boundary](docs/CLAIMS.md) |
| Researchers generating programs automatically | [Certificate and mutation checks](docs/ADVERSARIAL.md), [measurements](benchmarks/README.md). Treat the source definition as a separate review object. |
| Release reviewers | [Release record](docs/RELEASE.md), [ownership and license review](docs/LICENSING.md), [notices](NOTICE) |

The predecessor carried BSD-3-Clause terms. The candidate preserves that license text and upstream notices. The owner must approve rights and the proposed release scope before distribution. [License](LICENSE) · [Licensing review](docs/LICENSING.md)
