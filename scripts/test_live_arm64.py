#!/usr/bin/env python3
"""Live ARM64 Linux binary execution torture harness for hol2pan binaries.

Runs inside Docker `forge-arm64-tools:bookworm` (`--platform linux/arm64`) or natively
on ARM64 Linux, testing any 16-byte or 64-byte hol2pan ELF binary against a Python
oracle (derived directly from the pinned HOL4 spec) across:
  1. Multi-frame bulk stream (exact byte-for-byte output + exit code 0)
  2. Partial 1-byte trickle reads across stdin pipe (exercises shim partial-read loop)
  3. Empty EOF input (0 bytes -> 0 bytes, exit 0)
  4. Truncated tail (< frame_size trailing bytes dropped cleanly at EOF, exit 0)
  5. Broken pipe / EPIPE (stdout closed early -> output is exact prefix of full oracle)
  6. EINTR stress (SIGSTOP/SIGCONT interruptions during small-chunk reads)
"""
from __future__ import annotations

import argparse
import hashlib
import os
import signal
import struct
import subprocess
import sys
import threading
import time

U64_MASK = (1 << 64) - 1


def to_s64(u: int) -> int:
    u &= U64_MASK
    return u - (1 << 64) if u >= (1 << 63) else u


def to_u64(v: int) -> int:
    return v & U64_MASK


def clamp16_oracle(inp: bytes) -> bytes:
    out = bytearray()
    for off in range(0, len(inp) - (len(inp) % 16), 16):
        x, lim = struct.unpack_from("<QQ", inp, off)
        safe_lim = 10000 if lim > 10000 else lim
        clamped = safe_lim if x > safe_lim else x
        clipped = 1 if x > safe_lim else 0
        out += struct.pack("<QQ", clamped, clipped)
    return bytes(out)


def actuator_oracle(inp: bytes) -> bytes:
    prev_vel = 0
    prev_pos = 0
    estop_latched = 0
    step_count = 0
    out = bytearray()
    for off in range(0, len(inp) - (len(inp) % 64), 64):
        w0, w1, w2, w3, w4, w5, w6, w7 = struct.unpack_from("<8Q", inp, off)
        estop_now = 1 if (estop_latched != 0 or w3 != 0) else 0
        pos_s = to_s64(w2)
        pos_fault = 1 if (pos_s < -10000 or pos_s > 10000) else 0
        wd_fault = 1 if w6 == 0 else 0
        safe_stop = 1 if (estop_now != 0 or pos_fault != 0 or wd_fault != 0) else 0
        t_cap = 500 if w4 > 500 else w4
        v_cap = 2000 if w5 > 2000 else w5
        t_neg = to_u64(-t_cap)
        v_neg = to_u64(-v_cap)
        if to_s64(w0) > to_s64(t_cap):
            t_clamped = t_cap
        elif to_s64(w0) < to_s64(t_neg):
            t_clamped = t_neg
        else:
            t_clamped = w0
        slew_hi = to_u64(prev_vel + 50)
        slew_lo = to_u64(prev_vel - 50)
        if to_s64(w1) > to_s64(slew_hi):
            v_slewed = slew_hi
        elif to_s64(w1) < to_s64(slew_lo):
            v_slewed = slew_lo
        else:
            v_slewed = w1
        if to_s64(v_slewed) > to_s64(v_cap):
            v_clamped = v_cap
        elif to_s64(v_slewed) < to_s64(v_neg):
            v_clamped = v_neg
        else:
            v_clamped = v_slewed
        out_torque = 0 if safe_stop != 0 else t_clamped
        out_vel = 0 if safe_stop != 0 else v_clamped
        next_count = to_u64(step_count + 1)
        prev_vel = out_vel
        prev_pos = w2
        estop_latched = estop_now
        step_count = next_count
        out += struct.pack("<8Q", out_torque, out_vel, w2, estop_now, safe_stop, pos_fault, next_count, w7)
    return bytes(out)


def guardrail_oracle(inp: bytes) -> bytes:
    spent = 0
    budget_cap = 1000000
    allow_mask = 255
    last_nonce = 0
    tx_ok = 0
    out = bytearray()
    for off in range(0, len(inp) - (len(inp) % 64), 64):
        w0, w1, w2, w3, _w4, _w5, _w6, w7 = struct.unpack_from("<8Q", inp, off)
        rem_budget = to_u64(budget_cap - spent)
        allow = 1 if (w3 == 0 and w2 > last_nonce and (w1 & allow_mask) != 0 and w0 <= rem_budget) else 0
        spent = to_u64(spent + w0) if allow == 1 else spent
        last_nonce = w2 if allow == 1 else last_nonce
        tx_ok = to_u64(tx_ok + 1) if allow == 1 else tx_ok
        rem = to_u64(budget_cap - spent)
        out += struct.pack("<8Q", allow, spent, rem, last_nonce, tx_ok, budget_cap, allow_mask, w7)
    return bytes(out)


def pow_tarpit_oracle(inp: bytes) -> bytes:
    target = 0x0FFFFFFFFFFFFFFF
    allow_count = 0
    deny_count = 0
    out = bytearray()
    for off in range(0, len(inp) - (len(inp) % 64), 64):
        w0, w1, w2, w3, _w4, _w5, _w6, _w7 = struct.unpack_from("<8Q", inp, off)
        msg32 = struct.pack(">4Q", w0, w1, w2, w3)
        digest = hashlib.sha256(msg32).digest()
        dig0, dig1, dig2, dig3 = struct.unpack(">4Q", digest)
        allow = 1 if dig0 <= target else 0
        shrunk = (target >> 1) if target > 1 else 1
        target = 0x0FFFFFFFFFFFFFFF if allow == 1 else shrunk
        if allow == 1:
            allow_count = to_u64(allow_count + 1)
        else:
            deny_count = to_u64(deny_count + 1)
        out += struct.pack("<8Q", allow, target, allow_count, deny_count, dig0, dig1, dig2, dig3)
    return bytes(out)


def run_bulk(binary: str, inp: bytes) -> tuple[int, bytes]:
    p = subprocess.run([binary], input=inp, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    return p.returncode, p.stdout


def run_trickle_1byte(binary: str, inp: bytes) -> tuple[int, bytes]:
    p = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.stdin is not None and p.stdout is not None
    chunks: list[bytes] = []

    def reader() -> None:
        while True:
            b = p.stdout.read(4096)
            if not b:
                break
            chunks.append(b)

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    for i in range(len(inp)):
        p.stdin.write(inp[i : i + 1])
        p.stdin.flush()
        if i % 13 == 0:
            time.sleep(0.001)
    p.stdin.close()
    t.join(timeout=30)
    rc = p.wait(timeout=30)
    return rc, b"".join(chunks)


def run_eintr_stress(binary: str, inp: bytes) -> tuple[int, bytes]:
    p = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.stdin is not None and p.stdout is not None
    chunks: list[bytes] = []

    def reader() -> None:
        while True:
            b = p.stdout.read(4096)
            if not b:
                break
            chunks.append(b)

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    step = 7 if len(inp) > 200 else 3
    for off in range(0, len(inp), step):
        try:
            os.kill(p.pid, signal.SIGSTOP)
            time.sleep(0.002)
            os.kill(p.pid, signal.SIGCONT)
        except ProcessLookupError:
            break
        p.stdin.write(inp[off : off + step])
        p.stdin.flush()
        time.sleep(0.001)
    p.stdin.close()
    t.join(timeout=30)
    rc = p.wait(timeout=30)
    return rc, b"".join(chunks)


def run_epipe(binary: str, inp: bytes, keep_bytes: int) -> tuple[int, bytes]:
    def preexec() -> None:
        signal.signal(signal.SIGPIPE, signal.SIG_IGN)

    p = subprocess.Popen(
        [binary],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        preexec_fn=preexec,
    )
    assert p.stdin is not None and p.stdout is not None
    got = bytearray()
    p.stdin.write(inp[:keep_bytes])
    p.stdin.flush()
    while len(got) < keep_bytes:
        b = p.stdout.read(keep_bytes - len(got))
        if not b:
            break
        got += b
    p.stdout.close()
    try:
        p.stdin.write(inp[keep_bytes:])
        p.stdin.flush()
    except BrokenPipeError:
        pass
    try:
        p.stdin.close()
    except BrokenPipeError:
        pass
    rc = p.wait(timeout=30)
    return rc, bytes(got)


def run_full_torture(mode: str, binary: str, frame_sz: int, inp: bytes, want: bytes) -> None:
    rc, out = run_bulk(binary, inp)
    assert rc == 0 and out == want, f"{mode} bulk failed: rc={rc} got={out[:64].hex()} want={want[:64].hex()}"

    rc, out = run_trickle_1byte(binary, inp)
    assert rc == 0 and out == want, f"{mode} 1-byte trickle failed: rc={rc}"

    rc, out = run_eintr_stress(binary, inp)
    assert rc == 0 and out == want, f"{mode} EINTR stress failed: rc={rc}"

    rc, out = run_bulk(binary, b"")
    assert rc == 0 and out == b"", f"{mode} empty EOF failed: rc={rc} out={out!r}"

    tail = b"\xde\xad\xbe\xef\x01\x02\x03"
    rc, out = run_bulk(binary, inp + tail)
    assert rc == 0 and out == want, f"{mode} truncated tail failed: rc={rc}"

    rc, out = run_epipe(binary, inp, frame_sz)
    assert rc in (0, 1, 2) and want.startswith(out) and len(out) == frame_sz, (
        f"{mode} EPIPE failed: rc={rc} out_len={len(out)}"
    )

    print(
        f"LIVE_ARM64_PASS mode={mode} frames={len(inp) // frame_sz} "
        f"checks=bulk,trickle_1B,eintr,empty_eof,trunc_tail,epipe"
    )


def test_clamp16(binary: str) -> None:
    frames = [
        (0, 5000), (4999, 5000), (5000, 5000), (5001, 5000),
        (9999, 50000), (10000, 50000), (10001, 50000),
        (U64_MASK, U64_MASK), (42, 0), (0, 0),
    ]
    inp = b"".join(struct.pack("<QQ", x, lim) for x, lim in frames)
    run_full_torture("clamp16", binary, 16, inp, clamp16_oracle(inp))


def test_actuator(binary: str) -> None:
    frames = [
        (300, 100, 0, 0, 500, 2000, 1, 1),                      # normal ramp (+50 slew)
        (900, 200, 500, 0, 500, 2000, 1, 2),                    # torque clamped to 500, vel slewed to 100
        (to_u64(-800), to_u64(-300), 1000, 0, 400, 2000, 1, 3), # negative torque clamp -400, slew down to 50
        (100, 100, 10001, 0, 500, 2000, 1, 4),                  # pos fault > 10000 -> safe stop (0, 0)
        (100, 100, 0, 0, 500, 2000, 0, 5),                      # watchdog=0 -> transient safe stop
        (250, 40, to_u64(-5000), 0, 500, 2000, 1, 6),           # recovery after transient faults
        (250, 40, 0, 1, 500, 2000, 1, 7),                       # E-Stop latches permanently!
        (250, 40, 0, 0, 500, 2000, 1, 8),                       # E-Stop stays latched => torque=0, vel=0!
    ]
    inp = b"".join(struct.pack("<8Q", *f) for f in frames)
    want = actuator_oracle(inp)
    # Double-check latched estop produces 0 torque and 0 vel on frame 8
    f8 = struct.unpack_from("<8Q", want, 7 * 64)
    assert f8[0] == 0 and f8[1] == 0 and f8[3] == 1
    run_full_torture("actuator", binary, 64, inp, want)


def test_guardrail(binary: str) -> None:
    frames = [
        (100000, 0x01, 1, 0, 0, 0, 0, 10),   # allow (spent=100k, rem=900k)
        (50000,  0x01, 1, 0, 0, 0, 0, 11),   # deny: replay nonce=1
        (50000,  0x100, 2, 0, 0, 0, 0, 12),  # deny: disallowed category 0x100
        (950000, 0x04, 3, 0, 0, 0, 0, 13),   # deny: exceeds remaining 900k
        (900000, 0x80, 4, 0, 0, 0, 0, 14),   # allow exact remaining cap (spent=1M, rem=0)
        (1,      0x01, 5, 0, 0, 0, 0, 15),   # deny: exhausted cap
        (0,      0x00, 0, 1, 0, 0, 0, 16),   # status query (op_code=1)
    ]
    inp = b"".join(struct.pack("<8Q", *f) for f in frames)
    want = guardrail_oracle(inp)
    run_full_torture("guardrail", binary, 64, inp, want)


def test_pow_tarpit(binary: str) -> None:
    # Find one message whose SHA-256 top 64 bits <= 0x0FFFFFFFFFFFFFFF (ALLOW)
    # and two messages whose top 64 bits > 0x0FFFFFFFFFFFFFFF (DENY -> doubles difficulty twice!)
    allow_msg = None
    deny_msgs = []
    for i in range(1, 500):
        msg32 = struct.pack(">4Q", 0xCAFEBABE00000000 + i, 0x1122334455667788, i * 17, i * 31)
        top64 = struct.unpack(">Q", hashlib.sha256(msg32).digest()[:8])[0]
        w0, w1, w2, w3 = struct.unpack(">4Q", msg32)
        if top64 <= 0x0FFFFFFFFFFFFFFF and allow_msg is None:
            allow_msg = (w0, w1, w2, w3, 0, 0, 0, 1)
        elif top64 > 0x0FFFFFFFFFFFFFFF and len(deny_msgs) < 3:
            deny_msgs.append((w0, w1, w2, w3, 0, 0, 0, 2 + len(deny_msgs)))
        if allow_msg is not None and len(deny_msgs) == 3:
            break
    assert allow_msg is not None and len(deny_msgs) == 3
    frames = [deny_msgs[0], deny_msgs[1], allow_msg, deny_msgs[2]]
    inp = b"".join(struct.pack("<8Q", *f) for f in frames)
    want = pow_tarpit_oracle(inp)
    # Verify difficulty halving of target on consecutive DENYs
    r0 = struct.unpack_from("<8Q", want, 0)
    r1 = struct.unpack_from("<8Q", want, 64)
    assert r0[0] == 0 and r0[1] == (0x0FFFFFFFFFFFFFFF >> 1)
    assert r1[0] == 0 and r1[1] == (0x0FFFFFFFFFFFFFFF >> 2)
    run_full_torture("pow_tarpit", binary, 64, inp, want)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True, choices=["clamp16", "actuator", "guardrail", "pow_tarpit"])
    ap.add_argument("--binary", required=True)
    args = ap.parse_args()
    if args.mode == "clamp16":
        test_clamp16(args.binary)
    elif args.mode == "actuator":
        test_actuator(args.binary)
    elif args.mode == "guardrail":
        test_guardrail(args.binary)
    elif args.mode == "pow_tarpit":
        test_pow_tarpit(args.binary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
