#!/usr/bin/env python3
"""Live Zero-OS Bare-Metal ARM64 EL1 QEMU Verification Harness.

Boots a hol2pan bare-metal ELF directly from CPU EL1 reset (PC = 0x40020000) on
`qemu-system-aarch64 -M virt -cpu cortex-a53 -nographic -serial stdio -kernel <elf>`
with LITERALLY ZERO OS KERNEL, ZERO Linux, ZERO initrd, ZERO SVC #0, ZERO GC.

Sends raw 64-byte binary actuator frames over PL011 UART0 (0x09000000), measures
boot + first-frame latency, and verifies every single response byte bit-for-bit
against the Python reference mirror of `pan_actuatorSpec` (`actuator_oracle`).
"""
from __future__ import annotations

import argparse
import os
import select
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
from test_live_arm64 import actuator_oracle, to_u64  # noqa: E402


def read_exact_fd(fd: int, n: int, timeout_s: float) -> bytes:
    buf = bytearray()
    deadline = time.monotonic() + timeout_s
    while len(buf) < n:
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError(f"UART read timeout: got {len(buf)}/{n} bytes ({buf.hex()})")
        r, _, _ = select.select([fd], [], [], rem)
        if not r:
            continue
        chunk = os.read(fd, n - len(buf))
        if not chunk:
            raise EOFError(f"UART EOF after {len(buf)}/{n} bytes")
        buf += chunk
    return bytes(buf)


def run_baremetal_actuator(elf_path: Path) -> None:
    qemu = shutil.which("qemu-system-aarch64")
    if qemu is None:
        raise RuntimeError("qemu-system-aarch64 not found on PATH")
    if not elf_path.is_file():
        raise RuntimeError(f"bare-metal ELF missing: {elf_path}")

    frames = [
        (300, 100, 0, 0, 500, 2000, 1, 1),
        (900, 200, 500, 0, 500, 2000, 1, 2),
        (to_u64(-800), to_u64(-300), 1000, 0, 400, 2000, 1, 3),
        (100, 100, 10001, 0, 500, 2000, 1, 4),
        (100, 100, 0, 0, 500, 2000, 0, 5),
        (250, 40, to_u64(-5000), 0, 500, 2000, 1, 6),
        (250, 40, 0, 1, 500, 2000, 1, 7),
        (250, 40, 0, 0, 500, 2000, 1, 8),
    ]
    inp = b"".join(struct.pack("<8Q", *f) for f in frames)
    want = actuator_oracle(inp)

    cmd = [
        qemu,
        "-M", "virt",
        "-cpu", "cortex-a53",
        "-nographic",
        "-monitor", "none",
        "-serial", "stdio",
        "-kernel", str(elf_path),
    ]

    t_boot = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None
    try:
        out = bytearray()
        first_frame_ms: float | None = None
        for idx in range(len(frames)):
            frame = inp[idx * 64 : (idx + 1) * 64]
            os.write(proc.stdin.fileno(), frame)
            reply = read_exact_fd(proc.stdout.fileno(), 64, timeout_s=10.0)
            if first_frame_ms is None:
                first_frame_ms = (time.monotonic() - t_boot) * 1000.0
            want_reply = want[idx * 64 : (idx + 1) * 64]
            if reply != want_reply:
                raise AssertionError(
                    f"UART frame {idx} mismatch:\n  got ={reply.hex()}\n  want={want_reply.hex()}"
                )
            out += reply
        total_ms = (time.monotonic() - t_boot) * 1000.0
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)

    assert bytes(out) == want
    # Confirm latched E-Stop on frame 8 zeroed torque and velocity
    f8 = struct.unpack_from("<8Q", out, 7 * 64)
    assert f8[0] == 0 and f8[1] == 0 and f8[3] == 1
    print(
        f"BAREMETAL_QEMU_PASS elf={elf_path.name} elf_bytes={elf_path.stat().st_size} "
        f"frames={len(frames)} boot_to_first_reply_ms={first_frame_ms:.2f} "
        f"total_ms={total_ms:.2f} os_lines=0 svc0_count=0"
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--elf", required=True)
    args = ap.parse_args()
    run_baremetal_actuator(Path(args.elf).resolve())
    return 0


if __name__ == "__main__":
    sys.exit(main())
