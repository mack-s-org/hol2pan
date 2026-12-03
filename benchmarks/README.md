# Measurements

With the pinned tools installed, run the following command at the repository root.

```sh
python3 benchmarks/measure.py build/measurement-1
```

Choose a new directory for each run. Run sequentially on an idle host when comparing changes. The command records the exit code even on a failed replay. It keeps the log, per-stage wall times, the file digests, example terms and per-function CSV on a successful run. Local logs can contain installation paths.

Add `--backend` to include the compiler example in the same measured replay. This mode requires the public `pan_to_word` dependency described in the installation guide.

| Column | Unit and method |
|---|---|
| `precheck_us` | Wall time in microseconds for one invocation of the structural checker on the input equation. |
| `translate_including_proof_us` | Wall time for the complete `translate_def` call, including its own precheck, AST construction, proof generation, definition and certificate registration. Translation and inference are interleaved. Subtracting the precheck does not isolate a proof-only cost. |
| `body_term_nodes` | HOL4 `Term.term_size` on the right-hand side of the body definition. This counts internal HOL term structure. |
| `clock_bound` | Sufficient Pancake semantic ticks in the generated theorem. |
| `target_eval_us` | Wall time of HOL `EVAL` on the target evaluator for one fixed input, including construction of its evaluation proof. |

`iterate4` and `iterate16` use the same word operation and input with different iteration bounds. Their rows isolate a change in the bound. The other rows exercise different source constructs. Translation runs in declaration order in a single HOL process. Later functions can reuse derived type information. Per-stage replay time includes loading libraries and building the theories. Independent downstream builds can also pay the one-time upstream dependency cost.

No executable is distributed for these examples. Machine code size, production throughput and physical worst-case time have no measurements for them. The program size reported here is the typed AST size. Historical ELF and execution evidence has a different scope. [Evidence matrix](../docs/CLAIMS.md)

## Observations on the ARM64 review host

Two independent runs on Darwin ARM64 used the pinned HOL and CakeML checkouts and freshly built project theories. One used the stock HOL setup. The development run used an existing upstream compiler heap. Both produced the same 9,048-byte proof transcript. The stock run measured 33,826 μs to translate and certify the byte increment. Its direct target evaluation took 7,624 μs. Concurrent proof and toolchain builds were running on the host. The values are individual samples. [Stock run](data/native-stock.csv) · [Development run](data/native-development.csv)

In the stock run, increasing the loop count from 4 to 16 changed the body term size from 1,391 to 1,395 and the clock bound from 5 to 17. Direct model evaluation on input 2 took 230,886 μs and 739,154 μs respectively. Pancake retains the loop; the HOL syntax encoding of the numeral accounts for a difference in term size. Two points cannot establish asymptotic verification cost.

The two native sample files were collected during development. The candidate then clarified wording in proof-source comments and added a diagnostic for an out-of-range shift. The definitions and proof text of the four supporting theories are preserved. Use a fresh replay for measurements of the final tree.
