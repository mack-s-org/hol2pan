#!/usr/bin/env bash
# hol2pan Static Non-PIE Linux AArch64 ELF Builder (Zero-GC, _start = 0x420000)
# Usage:
#   targets/linux_arm64/shim/build_elf.sh <pan_arm8.S> <16|64> <out_dir> [bin_name]
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
ASM_PAN="${1:?usage: build_elf.sh <pan_arm8.S> <16|64> <out_dir> [bin_name]}"
FRAME_SIZE="${2:-16}"
OUT_DIR="${3:?missing out_dir}"
BIN_NAME="${4:-pan-kernel}"

if [ "$FRAME_SIZE" = "16" ]; then
  ASM_SHIM="$ROOT/targets/linux_arm64/shim/shim16.S"
elif [ "$FRAME_SIZE" = "64" ]; then
  ASM_SHIM="$ROOT/targets/linux_arm64/shim/shim64.S"
else
  echo "error: unsupported frame size '$FRAME_SIZE' (expected 16 or 64)" >&2
  exit 1
fi

LD_SCRIPT="$ROOT/targets/linux_arm64/shim/pan_slot.ld"
OUT_BIN="$OUT_DIR/$BIN_NAME"
OUT_HASH="$OUT_DIR/machine_bytes_hash.txt"

mkdir -p "$OUT_DIR"

if [ ! -f "$ASM_PAN" ]; then
  echo "error: missing $ASM_PAN (run Holmake first)" >&2
  exit 1
fi

ASM_PP="$OUT_DIR/pan_pp.s"
if command -v cc >/dev/null 2>&1; then
  cc -E -P -U__APPLE__ -U__MACH__ -D__ELF__ -x assembler-with-cpp "$ASM_PAN" -o "$ASM_PP"
elif command -v cpp >/dev/null 2>&1; then
  cpp -P -U__APPLE__ -U__MACH__ -D__ELF__ "$ASM_PAN" -o "$ASM_PP"
else
  echo "error: need cc or cpp to preprocess $ASM_PAN" >&2
  exit 1
fi

if [ "$(uname -s)" = "Linux" ] && [ "$(uname -m)" = "aarch64" ]; then
  as -o "$OUT_DIR/pan.o" "$ASM_PP"
  as -o "$OUT_DIR/shim.o" "$ASM_SHIM"
  ld --build-id=none -static -nostdlib -T "$LD_SCRIPT" -o "$OUT_BIN" "$OUT_DIR/pan.o" "$OUT_DIR/shim.o"
elif command -v aarch64-linux-gnu-as >/dev/null 2>&1 && command -v aarch64-linux-gnu-ld >/dev/null 2>&1; then
  aarch64-linux-gnu-as -o "$OUT_DIR/pan.o" "$ASM_PP"
  aarch64-linux-gnu-as -o "$OUT_DIR/shim.o" "$ASM_SHIM"
  aarch64-linux-gnu-ld --build-id=none -static -nostdlib -T "$LD_SCRIPT" -o "$OUT_BIN" "$OUT_DIR/pan.o" "$OUT_DIR/shim.o"
else
  DOCKER_IMG="${HOL2PAN_ARM64_DOCKER_IMAGE:-forge-arm64-tools:bookworm}"
  REL_PP="${ASM_PP#$ROOT/}"
  REL_SHIM="${ASM_SHIM#$ROOT/}"
  REL_OUT="${OUT_DIR#$ROOT/}"
  docker run --rm --platform linux/arm64 -v "$ROOT:/repo" "$DOCKER_IMG" sh -eu -c "
    as -o /repo/$REL_OUT/pan.o /repo/$REL_PP
    as -o /repo/$REL_OUT/shim.o /repo/$REL_SHIM
    ld --build-id=none -static -nostdlib -T /repo/targets/linux_arm64/shim/pan_slot.ld \
      -o /repo/$REL_OUT/$BIN_NAME /repo/$REL_OUT/pan.o /repo/$REL_OUT/shim.o
  "
fi

rm -f "$OUT_DIR/pan.o" "$OUT_DIR/shim.o" "$ASM_PP"

python3 -c '
import hashlib, pathlib, sys
p = pathlib.Path(sys.argv[1])
h = hashlib.sha256(p.read_bytes()).hexdigest()
pathlib.Path(sys.argv[2]).write_text(h + "\n")
print(f"built {p} ({p.stat().st_size} bytes) sha256={h}")
' "$OUT_BIN" "$OUT_HASH"
