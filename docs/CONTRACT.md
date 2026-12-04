# The per-function contract

The output of `hol2panTransLib.translate_def` is a Pancake body, its function declaration, their defining HOL equations, and a HOL theorem about the body. The input is a HOL theorem for a named function, usually its defining equation. HOL word operations in that equation supply the source semantics. The target semantics are CakeML's 64-bit instance of `panSem$evaluate`. The output is a typed HOL abstract syntax tree. No text parser, assembler, reference interpreter, or physical processor participates in this judgment.

The upstream definitions at the pinned revision specify exactly how a state and program evaluate. [Pancake expression semantics](https://github.com/CakeML/cakeml/blob/cd9155694c16831373ab695a670794f23282ed62/pancake/semantics/panSemScript.sml#L210) · [Pancake program semantics](https://github.com/CakeML/cakeml/blob/cd9155694c16831373ab695a670794f23282ed62/pancake/semantics/panSemScript.sml#L557)

## The kernel rule

The rule below is the statement of `hol2panCore$prog_return_body`. Its statement and proof are in [hol2panCoreScript.sml](../theories/hol2panCoreScript.sml).

```sml
∀K out sh p s v.
  no_named sh ∧
  shape_of v = sh ∧
  size_of_shape sh ≤ 32 ∧
  (∀d. shape_of d = sh ⇒
     prog_evals K out p (s with <| clock := s.clock - 1; locals := s.locals |+ (out, d) |>) v) ∧
  s.clock ≥ K + 1 ⇒
  ∃s'. panSem$evaluate
         (Seq Tick (Dec out sh (shape_val sh) (Seq p (Return (Var Local out)))), s) =
       (SOME (Return v), s') ∧
       s'.clock ≥ s.clock - (K + 1) ∧
       same_non_locals s' s
```

The first three premises require an anonymous return shape, the right value shape, and at most 32 words in the result. The translator proves them for the selected return type. The fourth premise is the main work. The generated statement must compute the result for **every** initial temporary with this shape. The proof uses `exp_evals_def` for pure expressions and `prog_evals_def` for assignments, scoped locals, branches, calls and loops. `eval_shape_val` supplies an inhabitant of the shape. The final premise gives the wrapper one tick in addition to the statement bound.

The translator normalizes the source right-hand side by equality proofs, builds the target and its proof together, applies the return rule, and relates the result to the original source constant using the input equation. It defines the generated body and declaration in the current theory, then saves `<function>_pan_wcet`. The declaration records parameter names and shapes, the body, and its result shape. The generated `<function>_pan_entry` theorem proves exactly which entry `panLang$functions` extracts from the singleton declaration list. The certificate evaluates the **body** with parameters already present in the locals map. Calling through a linked function table has an additional calling convention. See `translate_def`, `prog_call_rule` and the generated examples. [Translator](../src/hol2panTransLib.sml) · [Call rule](../theories/hol2panLoopScript.sml)

## Reading a generated certificate

In the following *schema*, `enc` stands for the actual HOL encoding term and `B` for the generated numeral. A caller must inspect the theorem instantiated for its own function.

```text
∀arguments s.
  s.clock ≥ B ∧ input-local lookups ∧ helper-code lookups ⇒
  ∃s'. evaluate (generated_body, s) =
         (SOME (Return (enc (source_function arguments))), s') ∧
       s'.clock ≥ s.clock − B ∧ same_non_locals s' s
```

For the wrapping byte example, an independent reader loaded this instance from the compiled `releaseExamples` theory. `make demo` regenerates it from the defining equation.

```text
⊢ ∀x s.
    s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w8_v x) ⇒
    ∃s'.
      evaluate (bump8_pan_body,s) = (SOME (Return (w8_v (bump8 x))),s') ∧
      s'.clock ≥ s.clock − 1 ∧ same_non_locals s' s
```

| Part | Meaning | Who establishes it |
| --- | --- | --- |
| Source equation and target body | The HOL constants and the type-specific encoding identify the computation. | The public entry requires an equation with zero open hypotheses and distinct variable parameters. The proof uses that equation and the generated body definition. An application must select the intended equation, check the certificate, and audit the input theory and theorem tags. |
| Input locals | Each selected parameter name maps to `SOME` of the encoded HOL argument. Names include the ordinal position. | The caller provides the initial state. The proof relates all well-represented inputs. |
| Helper table | Every lookup in the antecedent must return the exact parameter list, body and return shape for that helper, including dependencies. | A translation session rejects target-name reuse by a different source constant or type specialization. The caller provides a consistent code map. An installation or linking argument must establish these lookups. |
| Clock | The initial semantic clock is at least the generated nonnegative bound. | The caller supplies sufficient fuel. The proof bounds fuel use. |
| Result | Evaluation reaches a return value equal to the encoding of the source application. | The certificate proves existence of a final state under the premises. |
| Preservation | Globals, structure declarations, code, exception payload shapes, memory, both address sets, byte order, FFI state, base and top address are equal in the initial and final states. | `same_non_locals_def` defines the predicate. The proof establishes it. The public conclusion does not specify final locals. |

This is conditional **total correctness** for one invocation of a Pancake function body in the model. The existential final state and successful return give termination, in addition to value correspondence. With less fuel the implication imposes no outcome. The bound is an upper bound on the model's clock consumption. Branches use a maximum and a guarded loop can finish early. Tightness, elapsed time, processor cycles, interrupts, cache effects, ABI stack bytes, and hardware deadlines require other arguments.

The VLAN field example constructs a state that satisfies a nonempty helper table, both input bindings and the clock premise together. `packetHeader$decoder_installed` proves that its code map contains the generated byte-order decoder. `packetHeader$vlan_identifier_returns` uses that state to obtain a successful return for every pair of bytes. [Helper installation and evaluation](../examples/packetHeaderScript.sml)

When combining generated functions, pass their exported `(_pan_entry, _pan_wcet)` theorem pairs to `hol2panTransLib.linked_declarations`. It returns the declarations after checking that each certificate names its declaration body and every transitive helper lookup has a matching entry. It rejects missing entries and conflicting signatures or body constants, including across translation sessions. A caller that builds a Pancake code table directly must establish those lookup premises itself.

## Accepted syntax and representations

`check_v2_def` screens the equation. `norm_term_v2`, `trans_pure_v2`, and `trans_prog_v2` determine which screened terms yield certificates. The screen alone accepts more expressions than can be lowered. The table describes implemented cases. Example coverage is separately identified in [the evidence matrix](CLAIMS.md).

| Source | Target encoding or restriction |
| --- | --- |
| `word8`, `word16`, `word32`, `word64` | `ValWord` in a 64-bit Pancake state. Narrow values use zero extension. Narrow arithmetic preserves modular wraparound. |
| Booleans | One word. False has value 0 and true has value 1. Supports negation, conjunction, disjunction and equality. |
| Products, monomorphic acyclic records | Nested `RStruct` values and `Comb` shapes. Projections use field indices. Supports construction, projection and constant-field updates. A literal initialized from `ARB` must specify every field. The 32-word cap applies to return shapes. |
| Closed enumerations | A monomorphic datatype with two or more nullary constructors can use word tags in constructor order. Uses equality and case dispatch. |
| Word operators | All four widths have addition, subtraction, multiplication, bitwise AND/OR/XOR/complement, equality and unsigned ordering. Unary arithmetic minus and signed ordering have cases at 16, 32 and 64 bits. |
| Shifts and rotation | 16-, 32- and 64-bit shifts take concrete natural counts smaller than the width. Rotate-right has a 64-bit rule for counts below 64 and a 32-bit rule for counts 1–31. The 8-bit dispatcher has no shift rules and the 16-bit dispatcher has no rotate rule. |
| Casts and slices | `w2w` has cases among the four listed widths. `word_extract hi lo` supports a narrower result of 8, 16 or 32 bits with `hi = lo + result_width − 1` and `lo < source_width`. The exact HOL semantics of the extraction governs bits above the input width. |
| Control | Plain variable parameters, `let` including supported pair-pattern bindings, `if`, and calls to previously translated helpers with at least one argument. A zero-argument definition can be translated on its own. Use distinct target names within a linked set of functions. Whole-record and whole-pair equality have no lowering rule. |
| Iteration | `FUNPOW step k init` takes concrete numeral `k < 2^64`. A lambda or registered helper supplies the step. The translator builds a Pancake `While` and uses `prog_while_funpow`. Host integer and memory limits can make large instances fail. |
| Fuel recursion | `tailrec_while fuel guard step init` uses concrete fuel. The registration API accepts two equations: `f 0 a = a` and `f (SUC n) a = if guard a then f n (step a) else a`. It proves equivalence to the logical loop by induction. Translation specializes a wrapper at a concrete fuel. |
| Fixed data structures | The arena theory defines an eight-entry key/value record and an eight-element vector with a length field. The key 0 denotes an empty slot. `btab_props` and `bvec_props` specify the operations. Passing a value through the translator uses the same record semantics. |

Dynamic lists, options, closures as runtime values, symbolic runtime natural numbers, general recursion, polymorphic values and recursive or payload-bearing sums are outside the fragment. Shifts with variable counts, division, arbitrary memory access, and user-defined effects have no translation rule. A failure during screening or proof construction yields no successful result for that request. The unsupported class can affect the exception used. The SML interface is experimental.

Poly/ML reports non-exhaustive list patterns in the inherited lowering code. Those matches rely on the arity of an already recognized HOL constant. A failed invariant may surface as an ML exception during construction. Clients should treat any failed call as a failed translation. A successful export requires the checked theorem and declaration for the requested function.

The pure return theorem preserves the *final* Pancake memory and FFI fields. It describes value structures, not a byte layout for source records, a pointer aliasing discipline, or memory-mapped hardware. The separate `frame64_encode_decode` theorem in the loop theory has a 64-byte length premise. Its list-level codec lemmas alone do not translate a user program over dynamic lists. [Core definitions](../theories/hol2panCoreScript.sml) · [Word and recursion proofs](../theories/hol2panV2CoreScript.sml) · [Loop and codec proofs](../theories/hol2panLoopScript.sml) · [Fixed data structures](../theories/hol2panArenaScript.sml)

## Trust and compiler boundary

Typing, logical inference and definitions rely on HOL4 and its foundational HOL axioms. The concrete computation relies on HOL4's definitions of words and finite maps, and on the chosen upstream Pancake definitions. Semantic model fidelity is a separate assumption. Poly/ML, the host system, and the integrity of all loaded source and serialized theory files are part of reproducing an assurance result. The generator and tactics must produce an accepted HOL theorem. They can still select the wrong object, introduce a vacuous premise, or print a misleading result. Inspect the conclusion, input equation, generated target and proof provenance. A disk-import tag authenticates neither the file nor the claimed source revision.

For the flagship, the optional compiler example installs `bump8` and a small `main`. Its `entry_returns_bump8` theorem specifies the Pancake call. The `byte_program_to_word` equation computes the ARMv8-configured Pancake-to-wordLang front end on these declarations. This creates an intermediate program. The example contains no assertion about execution of those wordLang functions. [Compiler example](../examples/backend/releaseBackendScript.sml)

A path to machine code requires a well-formed closed Pancake program, initialized machine state, an instantiated backend correctness theorem, satisfaction of resource and FFI premises, and an identified set of bytes. The function-body theorem alone supplies none of those integration steps. The predecessor had per-example Linux and bare-metal model proofs. This candidate distributes the source-to-Pancake core. Consult the [historical evidence](CLAIMS.md) for what the predecessor proves and what its execution reports measure.

The predecessor documentation used “exact WCET”. Read the actual inequality in `prog_evals_def` and the generated return theorem. The numeral is explicit, and the bound can have slack. The interpretation throughout this release is a sufficient bound on the model clock.
