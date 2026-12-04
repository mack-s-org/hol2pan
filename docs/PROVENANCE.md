# Extraction and dependency closure

The input was the standalone development checkout of HOL2Pan, commit `7762c1bc652b4fe4d0f8fa8eb558508ec3f3e0ed`. The Forge repository contained a design note and identified HOL2Pan as a separate development. Its own machine results apply to a different toolchain.

## Source lineage

The digests identify whole original files at the named revision. The last column describes what is in the candidate. A reviewer with the original checkout can run `git show COMMIT:path | shasum -a 256`. An independent clone of the candidate requires no access to that checkout.

| Original | Candidate | Original SHA-256 | Disposition |
|---|---|---|---|
| `src/hol2panCoreScript.sml` | [`theories/hol2panCoreScript.sml`](../theories/hol2panCoreScript.sml) | `a4df84c08700554ffed7431ce121a087b3fee98974962e07f312ad27ab8fa96b` | Proof and definition text preserved. Editorial comments may differ. |
| `src/hol2panLoopScript.sml` | [`theories/hol2panLoopScript.sml`](../theories/hol2panLoopScript.sml) | `b907038f8f3f22e2f561f9708182fa74de8da4ec013f8a964500e46a4989fa90` | Proof and definition text preserved. Editorial comments may differ. |
| `compiler/hol2panV2CoreScript.sml` | [`theories/hol2panV2CoreScript.sml`](../theories/hol2panV2CoreScript.sml) | `36e6e5ad542fce48da059db55c325e0d913211d4b7325bf51098efe8a80e8e15` | Proof and definition text preserved. Editorial comments may differ. |
| `compiler/hol2panArenaScript.sml` | [`theories/hol2panArenaScript.sml`](../theories/hol2panArenaScript.sml) | `4880c20acf3a1b2f2b00ed07582a164c320869f55fe45fc8a8c95fdb79d2b997` | Proof and definition text preserved. Editorial comments may differ. |
| `compiler/hol2panTransLib.sml` | [`src/hol2panTransLib.sml`](../src/hol2panTransLib.sml) | `6ad71ced393dcbb2d412a38d54ee61187d42c99e7f670b0c5de9fb7d3921d69f` | Sections 1–9, with explicit certificate and declaration checks. The module runner is outside this API. |
| `src/hol2panCheck.sml` | [`src/hol2panCheck.sml`](../src/hol2panCheck.sml) | `519b94a2128293c16877ca34c30e2535d7ce27c75bc877cbbc4cd7cab8d80c4f` | Record recognizers, operator names and rejection exception required by the v2 translator. |

## Required at each boundary

| Boundary | Project-specific closure | External inputs |
|---|---|---|
| Function translation | Both SML sources and the Core, Loop, V2Core and Arena theories. Arena is loaded by the current translator even for scalar programs. | Pinned HOL4 with its kernel, word/bit proofs and data structures; pinned CakeML preamble, Pancake syntax and semantic theory, back-end word semantics, FFI definitions and the upstream dependencies these import; Poly/ML and host build tools. |
| Core verification | All four project theories, translator, example and audit theories, their Holmakefiles, and the standalone build driver. | Git for source identity, GNU timeout, Holmake, Python standard library. The driver starts with an empty project object directory. |
| Optional compiler example | The same code plus a two-declaration Pancake entry program and an in-logic compiler query. | CakeML's public Pancake-to-wordLang pass and its transitive dependencies. |
| Historical frame and ISA pipeline | Historical module generator, frame semantics and representation, CV compiler bridge, target configuration, ISA and shim proofs, example-specific compile/compose theorems, layout and byte checks. | Upstream architecture and compiler theories, target binary tools, operating-system or virtual-device models, and test environment. Native assembly inputs alone cannot replace the proof closure. |

The default verifier writes the actual transitive **logical ancestors** of the final selected proof roots to `build/ancestry.txt`. A logical ancestor list does not enumerate every executable used at build time. The bootstrap recipe gives the source pins and build entry points. The pinned upstream repositories include their own transitive Holmakefiles. Package repositories and the host OS remain environmental inputs. [Setup](INSTALL.md) · [Dependency lock](../third_party/upstream.lock)

## Extraction decisions

The earlier tree included 113 tracked files. The v1 library supplies an overlapping front end. The v2 function translator directly needs its record recognizers. Its later sections additionally depend on the frame and target theories. The old general build entry point invokes the historical gate and runtime. Copying these components would import material outside the public function API and the ownership review. The new demonstrations use the actual translator and public compiler operations, with fresh local checks.

The candidate starts a new Git history from the selected source. It carries the prior revision and individual file identities. Its Git objects omit earlier tooling, application-specific examples, binaries, heaps, gate logic, personal contact metadata and private development history. No project-specific theorem file, cached proof heap, compiler executable or OCI image is part of the archive. [IP and licensing review](LICENSING.md) · [Compiler evidence](CLAIMS.md)

The release-preparation commits use a role name and a reserved invalid email address. These commits record the extraction work. They do not identify a rightsholder or assign authorship of the imported proofs.

For a Git checkout, `git ls-tree -r HEAD` lists the committed file modes, blob IDs and paths. `git rev-list --objects --all` also includes reachable historical objects. The source archive stores the committed files as regular tar members under a single version directory. Use `tar -tvzf build/hol2pan-0.1.0-rc.2.tar.gz` to inspect its modes and paths. Regenerate it with `python3 scripts/source_archive.py --tag v0.1.0-rc.2 --out build/comparison.tar.gz` and compare the compressed bytes with `cmp`. The final exposure review compared the uncompressed members to their Git blobs and inspected the reachable history for developer paths, credential signatures, binary or generated artifacts and unrelated material. Those checks cannot establish legal ownership or detect every possible secret.
