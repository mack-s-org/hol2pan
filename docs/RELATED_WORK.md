# Related work and contribution

HOL2Pan takes an equation for a HOL4 function and constructs both a Pancake
body and a theorem about evaluation of that body. Its contribution is a
specific implementation of proof-producing synthesis for Pancake. The evidence
for this claim is the translator and its inference rules. The comparison below
covers published methods and primary implementations available at review time
(3 December 2026). It does not establish historical priority.

## What HOL2Pan supplies

| Component | Contribution | Primary artifact |
|---|---|---|
| Representation | HOL2Pan maps supported word widths, Booleans and products to values of the 64-bit Pancake model. It derives representations for supported user datatypes. Pancake supplies the value and shape definitions. | `hol2panCore` value encoders, `hol2panV2Core` narrow-word rules and `get_ty_info_v2` in [the translator](../src/hol2panTransLib.sml) |
| Proof-producing synthesis | HOL2Pan normalizes an equation by proof, selects rules for its subterms, builds a body term and saves a theorem for that particular function. Helpers introduce code-table lookup premises. | `norm_term_v2`, `trans_pure_v2`, `trans_prog_v2` and `translate_def` in [the translator](../src/hol2panTransLib.sml) |
| Resource reasoning | The statement rules compose sufficient bounds on the clock used by Pancake's evaluator. The fixed-iteration rule and fuel-bounded conditional-loop rule relate generated loops to logical iteration. This bound counts semantic ticks. | `prog_evals_def`, `prog_if_rule` and `prog_return_body` in [Core](../theories/hol2panCoreScript.sml), `prog_while_funpow` in [Loop](../theories/hol2panLoopScript.sml), `prog_tailrec_while_rule` in [V2Core](../theories/hol2panV2CoreScript.sml) |

These are implementation and artifact contributions. The general ideas of
shallow-to-deep translation, refinement predicates and per-program certificates
predate this work. Upstream projects supply the logic, proof kernel,
operational semantics, language and compiler.

## Closest comparisons

**HOL4 functions to assembly.** Li, Owens and Slind (ESOP 2007) compiled
recursion equations in HOL to assembly by combining verified transformations
and translation validation. Myreen, Slind and Gordon (CC 2009) generated code
and machine-code Hoare triples for ARM, x86 and PowerPC. The pinned HOL
distribution includes the interface `mc_define` and `mc_compile`. HOL2Pan
chooses a different target boundary. Its function certificate refers to a
Pancake body, its input locals and its evaluator clock. [ESOP paper](https://doi.org/10.1007/978-3-540-71316-6_15), [CC paper](https://www.cl.cam.ac.uk/~mom22/extensible-compilation.pdf), [HOL4 compiler interface](https://github.com/HOL-Theorem-Prover/HOL/blob/9783a49979c94c401ff8c0e51b2eefae7ea95ae3/examples/machine-code/compiler/compilerLib.sig)

**CakeML synthesis.** Myreen and Owens (ICFP 2012, JFP 2014) derive certificates
relating HOL functions to ML programs under the target operational semantics.
The CakeML translator represents source values with refinement invariants.
HOL2Pan follows that proof-producing approach and implements its own Pancake
value encoders and statement rules. Abrahamsson et al. (JAR 2020) extended
CakeML synthesis to state and exceptions, including references and I/O.
HOL2Pan's pure input contract does not cover that effect system. [Original paper](https://cakeml.org/icfp12/icfp12-myreen-owens.pdf), [journal treatment](https://cakeml.org/jfp14.pdf), [CakeML translator source](https://github.com/CakeML/cakeml/tree/cd9155694c16831373ab695a670794f23282ed62/translator), [monadic synthesis paper](https://doi.org/10.1007/s10817-020-09559-8)

**Pancake and the compiler.** Pohjola et al. (PLOS 2023) describe the
space-conscious imperative language and its use of CakeML's lower compiler
passes. Zhao et al. describe a driver verification workflow that takes Pancake
code as input and uses Viper. HOL2Pan takes a HOL function as input and builds
Pancake syntax using HOL inference. The upstream compiler theorem
`pan_to_target_compile_semantics` starts with whole-program compilation,
configuration, installation, initial-state and semantic premises. Its
conclusion permits resource limits. A function-body certificate by itself
does not discharge those premises. [Pancake project and publications](https://trustworthy.systems/projects/pancake/), [driver paper](https://arxiv.org/abs/2501.08249), [upstream compiler theorem](https://github.com/CakeML/cakeml/blob/cd9155694c16831373ab695a670794f23282ed62/pancake/proofs/pan_to_targetProofScript.sml#L1285)

**Decompilation into logic.** The pinned CakeML tree contains a proof-producing
Pancake decompiler. Its summation example parses `sum.pnk` and calls
`decompile_2_reduce` to obtain an interaction-tree representation. In earlier
HOL4 work Myreen, Gordon and Slind generated logical functions from ISA
instructions, with correspondence proved against the machine model. These
tools start from an existing program. HOL2Pan starts with the source
function that its result theorem must name. [Pancake decompiler](https://github.com/CakeML/cakeml/tree/cd9155694c16831373ab695a670794f23282ed62/pancake/decompiler), [summation example](https://github.com/CakeML/cakeml/blob/cd9155694c16831373ab695a670794f23282ed62/pancake/decompiler/examples/sumFuncScript.sml), [decompilation into logic](https://www.cl.cam.ac.uk/~mom22/decompilation/), [HOL4 decompiler interface](https://github.com/HOL-Theorem-Prover/HOL/blob/9783a49979c94c401ff8c0e51b2eefae7ea95ae3/examples/machine-code/decompiler/decompilerLib.sig)

**Functional models to low-level code outside HOL4.** Rupicola (PLDI 2022)
derives Bedrock2 programs from Gallina by proving relational compilation goals.
Its extensible rules express memory representations and imperative updates.
HOL2Pan's rules target Pancake locals, shapes and model clock use. The shared
idea is to construct code and semantic evidence together. This review found no
basis for attributing relational compilation, low-level synthesis or verified
code generation in general to HOL2Pan. [Rupicola paper](https://par.nsf.gov/servlets/purl/10413141), [author's technical account](https://people.csail.mit.edu/cpitcla/thesis/thesis.html)
