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

## Frozen candidate replay

The measured native replay used a clean clone at `981f3901b0c607f6ebe0d57d1b6e0cc6a6c9fdf9`, the pinned upstream checkouts and the stock HOL setup. The host was an Apple M1 Pro with 10 CPU cores, 16 GiB of RAM and macOS 27.0.1. Python was 3.10.11 and Poly/ML was 5.9.2. A separate Linux toolchain build ran concurrently. The run used `python3 benchmarks/measure.py --backend` with a new output directory. It exited 0 after 958.675 seconds. It rebuilt all four project theories, both example theories, the audit and the optional compiler example.

| Native result | Measurement |
|---|---:|
| Four supporting theory replays | 601.807 s |
| Scalar and packet example replays | 175.453 s |
| Independent contract and rejection checks | 75.637 s |
| Optional compiler example | 99.148 s |
| Byte increment, translation including its proof | 29,699 μs |
| Byte increment, direct evaluator proof on input 255 | 9,119 μs |

The project stage times include Holmake startup and linking. The [stage log](data/native-rc-stages.json) includes the translator build. The [per-function samples](data/native-rc.csv) record separate structural checks, body size, clock and evaluator time. All three proof transcripts matched the checked-in text byte for byte. The example audit enumerated [127 logical ancestors, including the packet root](data/packet-ancestry.txt). To verify the exact proof inputs against the source tree, run `sha256sum -c benchmarks/data/proof-inputs.sha256` at the RC1 repository root or use `shasum -a 256 -c` on macOS. [Input hashes](data/proof-inputs.sha256)

## Linux toolchain from source

The independent build started from the pinned Ubuntu 24.04 image and fetched the public source dependencies. It used Linux/ARM64, four build jobs, GCC 13.3.0, GNU ld 2.42, Python 3.12.3 and Poly/ML 5.9.2. The bootstrap log spanned 6,179.760 seconds. Reusing the freshly built toolchain layer, the frozen image build including the public compiler pass spanned 45.598 seconds. These intervals use the creation and final write times of the logs. The recorded image ID identifies the private local build. Docker image identity can vary on a rebuild. The recipe defaults to two jobs. To select the tested parallelism use `docker build --build-arg JOBS=4 -t hol2pan-review .`. [Image, source pins, UTC times and log hashes](data/linux-setup.json) · [Measured environment and all 187 package versions](data/linux-environment.txt)

The offline replay of the archived proof sources ran from 21:51:57 to 21:55:16 UTC on 3 December 2026 and exited 0. The elapsed interval was 199 seconds. Its three transcripts, input hash manifest and 127-entry logical ancestry list were byte-identical to the native results. The four supporting theories took 114.857 seconds. The examples took 45.203 seconds, the audit took 20.128 seconds and the compiler example took 18.509 seconds. The byte increment took 19,340 μs to translate with its proof. Direct evaluation of its target on the test input took 7,376 μs. The experiments used different environments and host loads. [Linux stage times](data/linux-rc-stages.json) · [Linux per-function measurements](data/linux-rc.csv)
