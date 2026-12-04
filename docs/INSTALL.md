# Installation and replay

## Fresh Linux environment

From the repository root, run these commands on a machine with Docker, network access for the image build, and enough disk for a C++ compiler, Poly/ML, HOL4 and CakeML. The image builds the three upstream projects from Git. The first build can take substantial time.

```sh
docker build --progress=plain -t hol2pan-verify .
docker run --rm --network=none hol2pan-verify make verify
docker run --rm --network=none hol2pan-verify make demo
docker run --rm --network=none hol2pan-verify make backend
```

`make verify` replays the four project theories, loads the translator to build the example theory, and runs its adversarial checks. `make demo` also prints the source equations, generated Pancake ASTs, certificates and sample evaluations. `make backend` also evaluates the upstream Pancake-to-wordLang compiler for one example. A successful run ends with `HOL2PAN_REPLAY_OK`. A proof, compilation, timeout or test failure gives a nonzero exit status. A successful invocation writes the proof transcripts, `ancestry.txt`, `inputs.sha256`, `replay.json` and `timings.csv` under `build/`. `inputs.sha256` identifies the project inputs copied before the first Holmake process starts. The core audit includes the exported releaseAudit theory. Backend mode audits the combined releaseAudit and releaseBackend closures and writes their union to ancestry.txt. The backend run also writes `build/backend.txt`. A disposable container discards this directory when it exits. Mount a writable host directory on `/opt/hol2pan-src/build` to keep these outputs.

## Native build

For an evidence record, use a new directory for each invocation, for example `python3 scripts/verify.py --demo --backend --output-dir build/run-001`. The driver replaces individual output files only after all requested stages pass. A failed rerun in a reused directory can leave earlier results there. A core-only run also leaves any earlier backend transcript in place.

Use GNU Make, GNU coreutils, Git, Python 3, a C/C++ toolchain, GMP and libffi development headers. The Dockerfile lists the Ubuntu packages. The bootstrap script expects an empty destination directory. Choose an absolute path without spaces. For example, on Ubuntu with these dependencies installed, run

```sh
sh scripts/bootstrap.sh "$PWD/toolchain"
export HOLDIR="$PWD/toolchain/HOL" CAKEMLDIR="$PWD/toolchain/cakeml"
export LD_LIBRARY_PATH="$PWD/toolchain/poly/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PATH="$PWD/toolchain/poly/bin:$HOLDIR/bin:$PATH"
make verify
make demo
(cd "$CAKEMLDIR/pancake" && Holmake --qof -j 2 pan_to_wordTheory.uo)
make backend
```

Use a directory outside the clone for the toolchain if you plan to package the source. The Docker recipe includes the optional `pan_to_word` prerequisite. An existing installation can use `make verify` after it builds the pinned HOL4 with `--stdknl` and the CakeML `misc/cakeml-heap` and `pancake/semantics/panPropsTheory.uo` targets. Set `HOLDIR`, `CAKEMLDIR` and, if necessary, the dynamic library path for Poly/ML. On macOS GNU `timeout` is usually named `gtimeout`. The native clean bootstrap recipe targets Linux.

## What the replay checks

The verifier requires both Git checkouts at the revisions in `third_party/upstream.lock` with unchanged tracked files. It copies project source, including the Holmakefiles, into a new temporary directory for each run. Each stage uses `Holmake --qof -j 1 --no_prereqs --no_preexecs --no-cache`, the installed standard HOL heap and the declared upstream semantics. No project theorem database, compiled SML object or project heap enters the build. Generated upstream theorem files in an existing toolchain are inputs to this mode. For greater independence, build the container from source. Use `docker build --no-cache ...` to disable reuse of Docker layers.

The Git object IDs fix the source of the three prover/compiler dependencies. The Dockerfile pins the Ubuntu base image by digest. Ubuntu package repository contents, the host kernel, CPU, Git, linker, compiler and container tooling remain environmental inputs. Semantic outputs should agree across clean runs. Timing samples and generated heap bytes can differ.

On an existing native installation the Git check establishes the identity of the tracked HOL4 and CakeML source. It does not authenticate the prover executable, Poly/ML runtime, kernel configuration, saved upstream heaps or untracked local files. The container recipe builds Poly/ML from its pin and requests the standard HOL kernel explicitly. Use a clean build for claims about tool provenance.

During upstream setup, CakeML tool discovery can scan the HOL4 ARM example directory. Its pinned `.hol_preexec` can fetch `HOL-Theorem-Prover/armv8.6-asl-snapshot` at `9f9bb9a9e6a133876152124ce3c30993a61fa7c9` and adjust generated documentation settings. The standalone proof replay disables these discovery hooks. The example theorem concludes a Pancake return over the model.
