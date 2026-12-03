#!/bin/sh
# Build the proof dependencies from upstream source in an empty directory.
set -eu
project=$(cd "$(dirname "$0")/.." && pwd)
. "$project/third_party/upstream.lock"
root=${1:?usage: bootstrap.sh EMPTY_DIRECTORY}
jobs=${JOBS:-2}
mkdir -p "$root"
root=$(cd "$root" && pwd)
if [ -n "$(ls -A "$root")" ]; then
    echo "Bootstrap needs an empty install directory: $root" >&2
    exit 2
fi
checkout() {
    git init -q "$3"
    git -C "$3" fetch --no-tags --depth=1 "$1" "$2"
    git -C "$3" checkout -q --detach FETCH_HEAD
    test "$(git -C "$3" rev-parse HEAD)" = "$2"
}
checkout https://github.com/polyml/polyml.git "$POLYML_REV" "$root/polyml"
checkout https://github.com/HOL-Theorem-Prover/HOL.git "$HOL4_REV" "$root/HOL"
checkout https://github.com/CakeML/cakeml.git "$CAKEML_REV" "$root/cakeml"
export HOLDIR="$root/HOL" CAKEMLDIR="$root/cakeml"
export PATH="$root/poly/bin:$HOLDIR/bin:$PATH"
export LD_LIBRARY_PATH="$root/poly/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cd "$root/polyml"
./configure --prefix="$root/poly" --enable-intinf-as-int --with-gmp
make -j "$jobs"
make compiler
make install
cd "$HOLDIR"
poly --script tools/smart-configure.sml
bin/build --stdknl -j "$jobs"
cd "$CAKEMLDIR/misc"
Holmake --qof -j "$jobs" cakeml-heap
cd "$CAKEMLDIR/pancake/semantics"
Holmake --qof -j "$jobs" panPropsTheory.uo
printf 'Built toolchain at %s\n' "$root"
