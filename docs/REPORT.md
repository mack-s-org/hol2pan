# HOL2Pan: per-function certificates for Pancake

## Abstract

HOL2Pan constructs an imperative program from a HOL4 equation and derives an evaluation theorem for the generated Pancake abstract syntax tree. The theorem relates a named HOL function to the target return value on a 64-bit Pancake state. It gives a sufficient clock bound and preserves the non-local fields of the state. This report describes the function interface extracted from the v2 development, the boundaries of that theorem, and the evidence available to a researcher replaying the artifact.

## Motivation and related work

An imperative implementation of a total word function can choose the wrong comparison, widen an addition without truncating, or preserve the wrong local across a call. A type-correct target can still implement the wrong function. The artifact makes the mapping inspectable at the level where these errors change program meaning.

Proof-producing synthesis in HOL, verified low-level code generation and the Pancake compiler all predate this artifact. HOL2Pan contributes the representation rules, the implementation that lowers this particular HOL fragment to Pancake, and certificate generation with per-function clock accounting. It reuses HOL4's kernel, word library, finite maps and proof tools, and CakeML's syntax, evaluator and compiler. Its specific use of those components is the basis of its novelty claim. [Primary-source comparison](RELATED_WORK.md)

## Formal semantics and correctness

HOL4 defines the source equation in classical higher-order logic. Fixed-width addition wraps, signed and unsigned comparisons have different constants, and a HOL record is a value. The target evaluator takes a statement and a state. It may return normally, with a value, with an error or with a timeout. The theorem selects the value-returning case. A caller supplies the input locals, any helper-table entries and enough clock. On those states the return value represents the application of the exact source constant. The proof bounds the decrease of the clock. It compares all fields in `same_non_locals` between the initial and final states.

The library establishes shape and return-size obligations during translation. The caller supplies the target state. These responsibilities are distinct even when the theorem has no open HOL hypotheses. A material implication can have a false antecedent. The flagship theorem gives an explicit family of initial states for which the byte function returns. [Rules and premises](CONTRACT.md) · [Claim matrix](CLAIMS.md)

## Algorithm

1. Inspect the equation, parameter types, body constructs and return size. Obtain a representation function and Pancake shape for each type.
2. Normalize the source with HOL equality proofs. These rewrites handle selected bindings, record operations, enum cases and registered recursion.
3. For a pure expression, choose an evaluation rule and combine the child proofs. A narrow-word addition introduces a mask. A signed narrow comparison requires the appropriate sign handling.
4. Compose statements in a local result variable. A branch uses a sufficient bound for either arm. A loop carries a counter, accumulator and invariant. A translated helper introduces an explicit lookup in the target code table.
5. Apply `prog_return_body`. Fold the equation at the returned source value, define the body and declaration, and check the shape of the closed theorem before exporting it. The entry equation names the declared function, parameter shapes, body and return shape.

There is no global correctness theorem for execution of the SML translator. For an accepted input, the logical product of the algorithm is the particular HOL theorem. The translator's failure to produce a certificate gives the caller no successful translation. A failed SML theory build should be discarded and retried in a fresh theory. HOL definition creation can have side effects before a later proof fails.

## Termination and compilation

For finite supported loops the iteration count is a HOL numeral. The loop rules justify decrement and guard behavior in the bounded target word. Fuel-indexed recursion requires a separate equality proved for a restricted base and recursive clause. Applying the return theorem gives total return *under the listed target premises*. It does not claim that ML proof search always finishes for any input. The outer replay runner enforces a wall-clock timeout.

Whole-program compilation requires an entry convention, installed code, resource bounds, compiler configuration and a correspondence theorem for target semantics. Earlier applications established instance-specific ARM64 model theorems under their own image and environment predicates. The independent evidence includes theorem database checks and guest execution of particular earlier binaries. It does not transfer an image theorem to a new source definition by analogy. [Historical machine evidence and reproducible commands](CLAIMS.md)

For the packaged byte example, `releaseBackend$entry_returns_bump8` evaluates an installed two-declaration entry call using three ticks. A separate equality `releaseBackend$byte_program_to_word` computes the pinned public compiler pass on exactly those declarations. The resulting wordLang functions have identifiers 70, 71 and 72. Deleting the main declaration yields an empty function list. This evidence establishes the compiler computation. A preservation proof about running that wordLang program or a particular executable needs further evidence. [Backend theorem, control and output](../examples/backend/README.md)

## Evaluation

The suite includes wrapping arithmetic, conditional selection, fixed iteration, restricted recursion, a byte-order operation and the identity function. A packet-header example combines the two-byte decoder with a VLAN identifier mask. Its code map witnesses the decoder premise for all input bytes. Removing the helper gives a modeled Error. Each example produces a body and full certificate, as well as a checked concrete source and target sample. The flagship returns byte zero for an input of 255. The unmasked mutation returns the target word 256.

The benchmark measures precheck, combined translation and proof generation, per-stage proof rebuild time, target AST size and direct Pancake model evaluation. Two iteration bounds exercise the same function shape. These measurements describe the implementation and host. The program clock is a semantic quantity. CPU cycles, physical deadlines and code size after instruction selection require separate experiments. [Measurement method and raw results](../benchmarks/README.md) · [Controls and failed trials](ADVERSARIAL.md)

## Trust, limitations and future work

The proof kernel, foundational HOL axioms, model definitions and integrity of the prover and imported theories underlie the claim. A client must identify the theorem that concerns its intended source, inspect its premises and establish the runtime satisfies them. A proof of an equation cannot validate the intent behind that equation. Code generation assisted by a language model has the same obligation.

The supported syntax is a finite collection of implementation rules. The name and signature scheme, ML exceptions and generated local names are experimental. The example set does not establish completeness, absence of bugs, or a tight cost bound. The two main extensions that would change the release boundary are an independently reproducible file-to-theorem binding for a distributable ARM64 binary and a public, example-specific whole-machine proof with explicit initialization and resource evidence. Any new construct needs a semantic rule and a counterexample test for a likely wrong lowering. [Trust boundary](CONTRACT.md) · [Release decisions](RELEASE.md)
