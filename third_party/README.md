# Upstream sources and notices

The build obtains the toolchain separately. This directory records the three
upstream source revisions and their exact top-level notices. The source
candidate includes no prebuilt theory files, compiler executable or ML heap.
The table links the repositories. The bootstrap reads [upstream.lock](upstream.lock).

| Upstream | Role | Notice from the pinned revision |
|---|---|---|
| [HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/9783a49979c94c401ff8c0e51b2eefae7ea95ae3) | HOL logic, libraries, proof kernel and Holmake | [HOL-COPYRIGHT](HOL-COPYRIGHT). The notice lists subtrees and files with separate terms. |
| [CakeML and Pancake](https://github.com/CakeML/cakeml/tree/cd9155694c16831373ab695a670794f23282ed62) | Pancake syntax, semantics and proof dependencies | [CakeML-LICENSE](CakeML-LICENSE). BSD-3-Clause. |
| [Poly/ML](https://github.com/polyml/polyml/tree/4557554077078decce4ce5f90da00a713cfc32e4) | Executes HOL4 and the translation library | [PolyML-COPYING](PolyML-COPYING). LGPL 2.1 text. Individual files retain their own headers. |

With the three Git checkouts available, compare the bundled notices with the
upstream objects. Set `POLYML_SOURCE` to the Poly/ML source checkout.

```sh
. ./third_party/upstream.lock
git -C "$HOLDIR" show "${HOL4_REV}:COPYRIGHT" | cmp third_party/HOL-COPYRIGHT -
git -C "$CAKEMLDIR" show "${CAKEML_REV}:LICENSE" | cmp third_party/CakeML-LICENSE -
git -C "$POLYML_SOURCE" show "${POLYML_REV}:COPYING" | cmp third_party/PolyML-COPYING -
```

Each successful comparison prints nothing and exits zero.

On the review host, HOL's directory scan also executed its `.hol_preexec`
hook in `examples/l3-machine-code/arm8/asl-equiv`. When the snapshot is
absent, the hook fetches an additional Arm architecture-description snapshot
at `9f9bb9a9e6a133876152124ce3c30993a61fa7c9`. Its repository includes an
Arm proprietary notice. The source archive includes no snapshot files.
Review its separate terms before distributing a toolchain or container
that includes them. [Pinned HOL hook helper](https://github.com/HOL-Theorem-Prover/HOL/blob/9783a49979c94c401ff8c0e51b2eefae7ea95ae3/examples/l3-machine-code/arm8/asl-equiv/get-armv8.6-hol-snapshot), [snapshot notice](https://github.com/HOL-Theorem-Prover/armv8.6-asl-snapshot/blob/9f9bb9a9e6a133876152124ce3c30993a61fa7c9/notice.md)
