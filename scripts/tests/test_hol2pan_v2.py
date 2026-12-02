#!/usr/bin/env python3
"""hol2pan v2 — Live ARM64 Functional Tests, Security Controls & Translator Negative Controls.

Verifies:
  1. Target A (`04_auto_clamp_guardrail`): Live ARM64 Linux (Docker) AND Zero-OS
     Bare-Metal EL1h (QEMU virt PL011 UART0) byte-for-byte identical outputs across
     OpClamp, OpGuard (with overflow protection), OpEstop, and OpReset.
  2. Target B (`05_bounded_tx_arena`): 1,000-op live ARM64 torture test covering
     flat 16-slot btable inserts, lookups, 200 duplicate replays, 700 overflow
     CapacityFull rejections with zero corruption of stored slots, and tail-recursive
     While-loop (`tx_mix_go 32`) digest equivalence.
  3. Target C (`06_auth_frame_cell`): Live ARM64 79-byte "AUTH-FRAME-V2:" packet
     authentication using Python `hmac.new(..., hashlib.sha256)`, verifying all 6
     security negative controls (bad domain, bad node, V1 downgrade, 1-bit MAC
     tamper, duplicate tx_id replay, capacity overflow) + Kirchhoff conservation.
  4. Translator Negative Control: Unbounded recursion & dynamic lists cleanly
     rejected with `Hol2PanReject` by `hol2panTransLib.translate_def`.
  5. Gate Negative Control: 1-bit ELF .text tamper (even with forged SHA-256) on
     `06_auth_frame_cell` rejected by `scripts/iron_law.py` (`CODE_BYTE_MISMATCH`).
  6. Gate Negative Control: Arbitrary `compiler_dir != compiler` in `GATE.manifest`
     rejected immediately by `scripts/iron_law.py` (`BAD_MANIFEST`).
"""
from __future__ import annotations

import hashlib
import hmac
import os
import select
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = ROOT / "scripts"
DOCKER_IMAGE = os.environ.get("HOL2PAN_ARM64_DOCKER_IMAGE", "forge-arm64-tools:bookworm")
HMAC_KEY = b"HOL2PAN-AUTH-CELL-HMAC-KEY-2026!"
MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MASK16 = (1 << 16) - 1


def pack_f64(*ws: int) -> bytes:
    assert len(ws) == 8
    return struct.pack("<8Q", *(w & MASK64 for w in ws))


def unpack_f64(data: bytes) -> list[tuple[int, ...]]:
    assert len(data) % 64 == 0, f"response length {len(data)} not multiple of 64"
    return [struct.unpack("<8Q", data[i : i + 64]) for i in range(0, len(data), 64)]


def run_linux_arm64(elf_rel: str, inp: bytes) -> bytes:
    cmd = [
        "docker", "run", "--rm", "-i",
        "--platform", "linux/arm64",
        "-v", f"{ROOT}:/work:ro",
        DOCKER_IMAGE,
        f"/work/{elf_rel}",
    ]
    r = subprocess.run(cmd, input=inp, capture_output=True, timeout=120)
    assert r.returncode == 0, f"{elf_rel} exited {r.returncode}: {r.stderr.decode(errors='replace')}"
    return r.stdout


def read_exact_fd(fd: int, n: int, timeout_s: float) -> bytes:
    buf = bytearray()
    deadline = time.monotonic() + timeout_s
    while len(buf) < n:
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError(f"UART read timeout: got {len(buf)}/{n} bytes")
        r, _, _ = select.select([fd], [], [], rem)
        if not r:
            continue
        chunk = os.read(fd, n - len(buf))
        if not chunk:
            raise EOFError(f"UART EOF after {len(buf)}/{n} bytes")
        buf += chunk
    return bytes(buf)


def run_baremetal_qemu(elf_path: Path, inp: bytes, expected_len: int) -> bytes:
    qemu = shutil.which("qemu-system-aarch64")
    assert qemu is not None, "qemu-system-aarch64 not found on PATH"
    proc = subprocess.Popen(
        [
            qemu, "-M", "virt", "-cpu", "cortex-a53",
            "-nographic", "-monitor", "none", "-serial", "stdio",
            "-kernel", str(elf_path),
        ],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None
    fd = proc.stdout.fileno()
    out = bytearray()
    try:
        for off in range(0, len(inp), 64):
            chunk = inp[off : off + 64]
            proc.stdin.write(chunk)
            proc.stdin.flush()
            out.extend(read_exact_fd(fd, 64, 15.0))
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
    assert len(out) == expected_len, f"QEMU UART returned {len(out)} bytes, expected {expected_len}"
    return bytes(out)


def s16(x: int) -> int:
    x &= MASK16
    return x - 0x10000 if x & 0x8000 else x


def ref_autoclamp(frames: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    prev_cmd = 0
    spent = 0
    estop = False
    steps = 0
    out = []
    for f in frames:
        tag = f[0] & 0xFF
        steps = (steps + 1) & MASK64
        if tag == 0:  # OpClamp
            if estop:
                prev_cmd = 0
                out.append((2, 0, spent, 1, 0, steps, 0, f[7]))
            else:
                cmd, lo, hi = s16(f[1]), s16(f[2]), s16(f[3])
                eff_lo, eff_hi = (lo, hi) if lo <= hi else (hi, lo)
                clamped = eff_lo if cmd < eff_lo else (eff_hi if cmd > eff_hi else cmd)
                prev_cmd = clamped & MASK16
                out.append((0, prev_cmd, spent, 0, 0, steps, 0, f[7]))
        elif tag == 1:  # OpGuard
            if estop:
                out.append((2, prev_cmd, spent, 1, 1, steps, 0, f[7]))
            else:
                amt, cap = f[4] & MASK32, f[5] & MASK32
                if spent <= cap and amt <= (cap - spent):
                    spent = (spent + amt) & MASK32
                    status = 0
                else:
                    status = 1
                out.append((status, prev_cmd, spent, 0, 1, steps, 0, f[7]))
        elif tag == 2:  # OpEstop
            prev_cmd = 0
            estop = True
            out.append((2, 0, spent, 1, 2, steps, 0, f[7]))
        else:  # OpReset
            if f[6] == 0xA5A55A5A:
                prev_cmd = 0
                spent = 0
                estop = False
                out.append((0, 0, 0, 0, 3, steps, 0, f[7]))
            else:
                out.append((3, prev_cmd, spent, 1 if estop else 0, 3, steps, 0, f[7]))
    return out


def test_target_a() -> None:
    print("[v2-test 1/6] Target A (04_auto_clamp_guardrail): Linux ARM64 + Bare-Metal EL1h QEMU...")
    reqs = [
        (0, (-500) & MASK16, (-100) & MASK16, 100, 0, 0, 0, 101),  # signed min clamp -> -100
        (0, 500, (-100) & MASK16, 100, 0, 0, 0, 102),              # signed max clamp -> 100
        (0, (-42) & MASK16, (-100) & MASK16, 100, 0, 0, 0, 103),   # in-range -> -42
        (0, 80, 50, (-50) & MASK16, 0, 0, 0, 104),                 # inverted bounds -> 50
        (1, 0, 0, 0, 100, 250, 0, 105),                            # guard allow -> spent=100
        (1, 0, 0, 0, 150, 250, 0, 106),                            # guard allow -> spent=250
        (1, 0, 0, 0, 1, 250, 0, 107),                              # guard deny -> status=1
        (1, 0, 0, 0, 0xFFFFFFF0, 0xFFFFFFFF, 0, 108),              # u32 wraparound attack -> deny
        (2, 0, 0, 0, 0, 0, 0, 109),                                # estop latch
        (0, 10, (-100) & MASK16, 100, 0, 0, 0, 110),               # clamp while estop -> status=2
        (1, 0, 0, 0, 1, 1000, 0, 111),                             # guard while estop -> status=2
        (3, 0, 0, 0, 0, 0, 0x12345678, 112),                       # reset bad token -> status=3
        (3, 0, 0, 0, 0, 0, 0xA5A55A5A, 113),                       # reset good token -> status=0
        (0, 25, (-100) & MASK16, 100, 0, 0, 0, 114),               # clamp after reset -> 25
    ]
    inp = b"".join(pack_f64(*r) for r in reqs)
    expected = ref_autoclamp(reqs)

    linux_out = run_linux_arm64("examples/04_auto_clamp_guardrail/build/autoclamp-arm64", inp)
    assert unpack_f64(linux_out) == expected, "Target A Linux output mismatch"

    bm_elf = ROOT / "examples" / "04_auto_clamp_guardrail" / "baremetal" / "build" / "autoclamp-baremetal.elf"
    bm_out = run_baremetal_qemu(bm_elf, inp, len(inp))
    assert bm_out == linux_out, "Target A Bare-Metal QEMU UART output differs from Linux ELF"
    print(f"  PASS: {len(reqs)} frames verified on Linux ARM64 AND Bare-Metal EL1h QEMU (byte-identical)")


def ref_tx_mix(iters: int, seed: int) -> int:
    a, b = iters & MASK64, seed & MASK64
    for _ in range(32):
        if a > 0:
            b = ((b * 6364136223846793005) + a + 1) & MASK64
            a = (a - 1) & MASK64
        else:
            break
    return b


def test_target_b() -> None:
    print("[v2-test 2/6] Target B (05_bounded_tx_arena): 1,000-op live ARM64 torture test...")
    reqs: list[tuple[int, ...]] = []
    nonce = 1
    # 1. Insert 8 unique keys (fills all 8 (k, v) = 16 word64 slots)
    for i in range(1, 9):
        reqs.append((0, 0x1000 + i, i * 111, 0, 0, 0, 0, nonce))
        nonce += 1
    # 2. Lookup all 8 keys + 2 missing keys
    for i in range(1, 11):
        reqs.append((1, 0x1000 + i, 0, 0, 0, 0, 0, nonce))
        nonce += 1
    # 3. 200 duplicate replays across keys 1..8
    for r in range(200):
        k = 0x1000 + (r % 8) + 1
        reqs.append((0, k, 999999, 0, 0, 0, 0, nonce))
        nonce += 1
    # 4. 700 overflow inserts (all must return CapacityFull = 2, zero memory corruption!)
    for ov in range(700):
        reqs.append((0, 0x5000 + ov, ov + 1, 0, 0, 0, 0, nonce))
        nonce += 1
    # 5. Re-verify all 8 stored entries are 100% uncorrupted after 700 overflows
    for i in range(1, 9):
        reqs.append((1, 0x1000 + i, 0, 0, 0, 0, 0, nonce))
        nonce += 1
    # 6. 70 tail-recursive While-loop TxMixLoop checks + 4 TxStats
    for m in range(70):
        reqs.append((3, m % 40, 0xCAFE0000 + m, 0, 0, 0, 0, nonce))
        nonce += 1
    for _ in range(4):
        reqs.append((2, 0, 0, 0, 0, 0, 0, nonce))
        nonce += 1

    assert len(reqs) == 1000
    inp = b"".join(pack_f64(*r) for r in reqs)
    out = unpack_f64(run_linux_arm64("examples/05_bounded_tx_arena/build/txarena-arm64", inp))
    assert len(out) == 1000

    # Reference simulation
    table: dict[int, int] = {}
    acc = dups = fulls = tot = 0
    for idx, (req, got) in enumerate(zip(reqs, out)):
        op, w1, w2, n = req[0] & 0xFF, req[1], req[2], req[7]
        if op == 0:
            if w1 == 0 or w1 in table:
                dups += 1
                exp = (1, 0, acc, dups, fulls, tot, w1, n)
            elif len(table) < 8:
                table[w1] = w2
                acc += 1
                tot = (tot + w2) & MASK64
                exp = (0, w2, acc, dups, fulls, tot, w1, n)
            else:
                fulls += 1
                exp = (2, 0, acc, dups, fulls, tot, w1, n)
        elif op == 1:
            if w1 in table:
                exp = (0, table[w1], acc, dups, fulls, tot, w1, n)
            else:
                exp = (3, 0, acc, dups, fulls, tot, w1, n)
        elif op == 2:
            exp = (0, acc, acc, dups, fulls, tot, 0, n)
        else:
            exp = (0, ref_tx_mix(w1, w2), acc, dups, fulls, tot, w1, n)
        assert got == exp, f"Target B mismatch at op {idx}: got={got} exp={exp}"
    assert acc == 8 and dups == 200 and fulls == 700
    print("  PASS: 1,000/1,000 ops exact (8 inserts, 200 duplicates, 700 CapacityFull w/ 0 corruption, 70 While loops)")


def build_auth_pkt(
    hdr: bytes = b"AUTH-FRAME-V2:",
    domain_id: int = 0x1001,
    node_id: int = 0x2002,
    phase_id: int = 2,
    edge_tag: int = 1,
    tx_id: int = 101,
    amount: int = 500,
    meta: int = 0x1122334455667788,
    ver_byte: int = 2,
    flip_mac_bit: tuple[int, int] | None = None,
) -> bytes:
    assert len(hdr) == 14
    body = hdr + struct.pack("<HHBBQQQBBB", domain_id, node_id, phase_id, edge_tag,
                             tx_id, amount, meta, ver_byte, 0, 0)
    assert len(body) == 47
    mac = bytearray(hmac.new(HMAC_KEY, body, hashlib.sha256).digest())
    if flip_mac_bit is not None:
        byte_i, bit_i = flip_mac_bit
        mac[byte_i] ^= 1 << bit_i
    pkt = body + bytes(mac)
    assert len(pkt) == 79
    return pkt


def pkt_to_frames(pkt: bytes, nonce_base: int) -> list[tuple[int, ...]]:
    assert len(pkt) == 79
    padded = pkt + b"\x00"
    ws = struct.unpack("<10Q", padded)
    f_stage = (0, ws[0], ws[1], ws[2], ws[3], ws[4], ws[5], nonce_base)
    f_commit = (1, ws[6], ws[7], ws[8], ws[9], 0, 0, nonce_base + 1)
    return [f_stage, f_commit]


def test_target_c() -> None:
    print("[v2-test 3/6] Target C (06_auth_frame_cell): 6 security negative controls + RFC 2104 HMAC-SHA256...")
    cases: list[tuple[str, list[tuple[int, ...]], int]] = [
        ("valid_credit", pkt_to_frames(build_auth_pkt(edge_tag=1, tx_id=101, amount=500), 10), 0),
        ("valid_debit",  pkt_to_frames(build_auth_pkt(edge_tag=2, tx_id=102, amount=175), 20), 0),
        ("bad_domain",   pkt_to_frames(build_auth_pkt(domain_id=0x9999, tx_id=201, amount=999), 30), 1),
        ("bad_node",     pkt_to_frames(build_auth_pkt(node_id=0x8888, tx_id=202, amount=999), 40), 2),
        ("v1_hdr",       pkt_to_frames(build_auth_pkt(hdr=b"AUTH-FRAME-V1:", tx_id=203, amount=999), 50), 3),
        ("v1_ver_byte",  pkt_to_frames(build_auth_pkt(ver_byte=1, tx_id=204, amount=999), 60), 3),
        ("mac_bit0",     pkt_to_frames(build_auth_pkt(tx_id=205, amount=999, flip_mac_bit=(0, 0)), 70), 4),
        ("mac_bit31",    pkt_to_frames(build_auth_pkt(tx_id=206, amount=999, flip_mac_bit=(31, 7)), 80), 4),
        ("replay_101",   pkt_to_frames(build_auth_pkt(edge_tag=1, tx_id=101, amount=500), 90), 5),
    ]
    # Fill remaining 6 slots (tx_id 103..108) and trigger CapacityFull on 9th unique tx_id 109
    for k in range(103, 109):
        cases.append((f"fill_{k}", pkt_to_frames(build_auth_pkt(edge_tag=1, tx_id=k, amount=10), 100 + k * 2), 0))
    cases.append(("capacity_full", pkt_to_frames(build_auth_pkt(edge_tag=1, tx_id=109, amount=999), 400), 6))

    all_frames: list[tuple[int, ...]] = []
    for _, fs, _ in cases:
        all_frames.extend(fs)
    # Append OpQuery checks for tx_id 101, 102, and unaccepted 205
    all_frames.append((2, 101, 0, 0, 0, 0, 0, 901))
    all_frames.append((2, 102, 0, 0, 0, 0, 0, 902))
    all_frames.append((2, 205, 0, 0, 0, 0, 0, 903))

    inp = b"".join(pack_f64(*r) for r in all_frames)
    out = unpack_f64(run_linux_arm64("examples/06_auth_frame_cell/build/authcell-arm64", inp))
    assert len(out) == len(all_frames)

    pos = 0
    for name, _, exp_status in cases:
        st_resp = out[pos]
        cm_resp = out[pos + 1]
        pos += 2
        assert st_resp[0] == 0, f"{name}: stage failed {st_resp}"
        assert cm_resp[0] == exp_status, f"{name}: expected status {exp_status}, got {cm_resp}"
        credit, debit, net = cm_resp[2], cm_resp[3], cm_resp[4]
        assert ((net + debit) & MASK64) == credit, f"{name}: Kirchhoff violated! {cm_resp}"

    # Verify final balances: credit = 500 + 6*10 = 560, debit = 175, net = 385, accepted = 8, rejected = 8
    q101, q102, q205 = out[pos], out[pos + 1], out[pos + 2]
    assert q101[0] == 0 and q101[1] == 500, f"OpQuery(101) bad: {q101}"
    assert q102[0] == 0 and q102[1] == 175, f"OpQuery(102) bad: {q102}"
    assert q205[0] == 9 and q205[1] == 0,   f"OpQuery(205) should be absent: {q205}"
    assert (q101[2], q101[3], q101[4], q101[5], q101[6]) == (560, 175, 385, 8, 8), f"Final totals bad: {q101}"
    print("  PASS: All 6 security negative controls + CapacityFull + Kirchhoff (385+175=560) + RFC 2104 HMAC-SHA256 exact!")


def test_translator_rejections() -> None:
    print("[v2-test 4/6] Translator Negative Controls: unbounded recursion & dynamic lists rejected with Hol2PanReject...")
    hol_bin = shutil.which("hol")
    assert hol_bin is not None, "hol not found on PATH"
    cakeml = os.environ["CAKEMLDIR"]
    heap = f"{cakeml}/cv_translator/cake_compile_heap"
    sml = """
load "hol2panTransLib";
open HolKernel Parse boolLib bossLib wordsLib;
val _ = new_theory "tmp_v2_neg";
val bad_rec_def = tDefine "bad_rec" `bad_rec (x:word64) : word64 = if x = 0w then 0w else bad_rec (x - 1w)` (WF_REL_TAC `measure w2n` \\\\ Cases \\\\ simp [wordsTheory.word_sub_def]);
val bad_list_def = Define `bad_list (xs:word64 list) : word64 = if xs = [] then 0w else HD xs`;
val r1 = (ignore (hol2panTransLib.translate_def bad_rec_def); "UNEXPECTED_PASS")
         handle hol2panTransLib.Hol2PanReject msg => "REJECTED_OK: " ^ msg;
val r2 = (ignore (hol2panTransLib.translate_def bad_list_def); "UNEXPECTED_PASS")
         handle hol2panTransLib.Hol2PanReject msg => "REJECTED_OK: " ^ msg;
val _ = print ("NEG_REC=" ^ r1 ^ "\\n");
val _ = print ("NEG_LIST=" ^ r2 ^ "\\n");
"""
    r = subprocess.run(
        [hol_bin, "--zero", f"--holstate={heap}"],
        cwd=ROOT / "compiler",
        input=sml,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert "NEG_REC=REJECTED_OK:" in r.stdout, f"unbounded recursion not rejected:\n{r.stdout}\n{r.stderr}"
    assert "NEG_LIST=REJECTED_OK:" in r.stdout, f"dynamic list not rejected:\n{r.stdout}\n{r.stderr}"
    print("  PASS: Both unbounded recursion and dynamic list rejected cleanly with Hol2PanReject")


def test_authcell_1bit_elf_tamper() -> None:
    print("[v2-test 5/6] Gate Negative Control: 1-bit ELF tamper on 06_auth_frame_cell rejected by iron_law.py...")
    tmp_base = ROOT / "examples" / "_tmp_v2_tamper_test"
    if tmp_base.exists():
        shutil.rmtree(tmp_base)
    try:
        src = ROOT / "examples" / "06_auth_frame_cell"
        shutil.copytree(src, tmp_base)
        rel_dst = tmp_base.relative_to(ROOT).as_posix()
        sh = tmp_base / "SPEC_HASHES.sha256"
        sh.write_text(sh.read_text().replace("examples/06_auth_frame_cell", rel_dst))
        mf = tmp_base / "GATE.manifest"
        mf.write_text(mf.read_text().replace("examples/06_auth_frame_cell", rel_dst))
        # Flip 1 bit inside ELF .text Pancake code AND update pinned SHA-256 to prove byte-exact ELF audit
        sys.path.insert(0, str(SCRIPTS_DIR))
        import elf64_check
        elf_p = tmp_base / "build" / "authcell-arm64"
        data = bytearray(elf_p.read_bytes())
        parsed = elf64_check.parse_elf64(bytes(data))
        rx = [s for s in parsed["loads"] if s["flags"] & elf64_check.PF_X][0]
        flip_off = rx["offset"] + (0x4000B8 - rx["vaddr"])
        data[flip_off] ^= 0x01
        elf_p.write_bytes(bytes(data))
        (tmp_base / "build" / "machine_bytes_hash.txt").write_text(
            hashlib.sha256(bytes(data)).hexdigest() + "\n"
        )
        r = subprocess.run(
            [sys.executable, str(SCRIPTS_DIR / "iron_law.py"), "--manifest", str(mf)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert r.returncode != 0 and "end_to_end=false" in r.stdout, f"1-bit ELF tamper was NOT rejected!\n{r.stdout}\n{r.stderr}"
        assert "CODE_BYTE_MISMATCH" in r.stdout, f"Expected CODE_BYTE_MISMATCH, got:\n{r.stdout}"
        print(f"  PASS: 1-bit ELF .text tamper (w/ forged SHA-256) rejected cleanly ({r.stdout.strip().splitlines()[-1]})")
    finally:
        if tmp_base.exists():
            shutil.rmtree(tmp_base)


def test_bad_compiler_dir_rejected() -> None:
    print("[v2-test 6/6] Gate Negative Control: arbitrary compiler_dir != 'compiler' rejected by iron_law.py...")
    with tempfile.TemporaryDirectory(prefix="hol2pan-bad-comp-") as td:
        mf = Path(td) / "GATE.manifest"
        src_mf = (ROOT / "examples" / "06_auth_frame_cell" / "GATE.manifest").read_text()
        mf.write_text(src_mf.replace("compiler_dir=compiler", "compiler_dir=examples/06_auth_frame_cell"))
        r = subprocess.run(
            [sys.executable, str(SCRIPTS_DIR / "iron_law.py"), "--manifest", str(mf)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r.returncode != 0 and "end_to_end=false" in r.stdout and "BAD_MANIFEST" in r.stdout, (
            f"arbitrary compiler_dir was NOT rejected!\n{r.stdout}\n{r.stderr}"
        )
        print(f"  PASS: arbitrary compiler_dir rejected cleanly ({r.stdout.strip().splitlines()[-1]})")


def main() -> int:
    test_target_a()
    test_target_b()
    test_target_c()
    test_translator_rejections()
    test_authcell_1bit_elf_tamper()
    test_bad_compiler_dir_rejected()
    print("\nALL 6/6 HOL2PAN V2 VERIFICATION & NEGATIVE CONTROL SUITES PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
