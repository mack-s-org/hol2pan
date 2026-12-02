#!/usr/bin/env python3
"""Pure-Python ELF64 AArch64 structural, zero-GC, no-SVC0, and zero-gap byte verifier for hol2pan.

Binds HOL4-extracted machine bytes AND exact HOL4 layout virtual addresses
(`theorem_layout.txt`) directly to static non-PIE ARM64 ELF PT_LOAD segments.

Supports:
  - Linux ARM64 zero-GC binaries (`target_mode=linux`, `_start=0x420000`, `code_bytes <= 16,384`)
  - Bare-Metal ARM64 EL1 unikernels (`target_mode=baremetal`, `0x40000000+`, `0` total `svc #0`)
"""
from __future__ import annotations

import struct
from pathlib import Path

ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
ET_EXEC = 2
EM_AARCH64 = 183

PT_LOAD = 1
PT_DYNAMIC = 2
PT_INTERP = 3
PT_NOTE = 4
PT_GNU_STACK = 0x6474E551
PT_GNU_PROPERTY = 0x6474E553
ALLOWED_PTYPES = {PT_LOAD, PT_NOTE, PT_GNU_STACK, PT_GNU_PROPERTY}
PAGE_SIZE = 4096

PF_X = 1
PF_W = 2
PF_R = 4

SHT_SYMTAB = 2

LO55_LIMIT = 1 << 55
MAX_ZERO_GC_CODE_BYTES = 16384
ARM64_NOP = b"\x1f\x20\x03\xd5"
ARM64_UDF0 = b"\x00\x00\x00\x00"
ARM64_SVC0 = b"\x01\x00\x00\xd4"

LINUX_REQUIRED_LAYOUT_KEYS = (
    "veneers_base",
    "ffirecv_veneer",
    "ffisend_veneer",
    "install_veneer",
    "exit_veneer",
    "cake_main",
    "cb_begin",
    "cb_end",
    "cbspace",
    "shim_base",
    "ffirecv",
    "ffisend",
    "cml_exit",
    "cml_install",
    "shim_end",
    "cml_heap",
    "cml_stack",
    "cml_stackend",
    "cake_bitmaps",
    "bm_buf_end",
    "rx_tmp",
    "pan_heap",
    "pan_stack",
    "pan_stackend",
    "frame_bytes",
)

BAREMETAL_REQUIRED_LAYOUT_KEYS = (
    "veneers_base",
    "cake_main",
    "cb_begin",
    "cb_end",
    "shim_base",
    "shim_end",
    "cml_heap",
    "cake_bitmaps",
    "bm_buf_end",
    "pan_heap",
    "pan_stack",
    "pan_stackend",
    "frame_bytes",
)


class ElfError(ValueError):
    """Raised when an ELF violates structural, zero-GC, no-SVC0, or byte-equivalence invariants."""


def parse_layout(text: str, baremetal: bool = False) -> dict[str, int]:
    out: dict[str, int] = {}
    for line in text.splitlines():
        s = line.strip()
        if not s or "=" not in s:
            continue
        k, v = s.split("=", 1)
        k, v = k.strip(), v.strip()
        if k in out:
            raise ElfError(f"LAYOUT_DUPLICATE_KEY ({k})")
        try:
            out[k] = int(v, 0)
        except ValueError as exc:
            raise ElfError(f"LAYOUT_BAD_INT ({k}={v})") from exc
    req = BAREMETAL_REQUIRED_LAYOUT_KEYS if baremetal else LINUX_REQUIRED_LAYOUT_KEYS
    missing = [k for k in req if k not in out]
    if missing:
        raise ElfError("LAYOUT_MISSING_KEYS (" + ",".join(missing) + ")")
    return out


def parse_elf64(data: bytes) -> dict:
    if len(data) < 64 or data[:4] != ELF_MAGIC:
        raise ElfError("ELF_BAD_MAGIC")
    ei_class, ei_data = data[4], data[5]
    if ei_class != ELFCLASS64 or ei_data != ELFDATA2LSB:
        raise ElfError(f"ELF_BAD_CLASS_OR_ENDIAN (class={ei_class}, data={ei_data})")

    (
        e_type,
        e_machine,
        _e_version,
        e_entry,
        e_phoff,
        e_shoff,
        _e_flags,
        _e_ehsize,
        e_phentsize,
        e_phnum,
        e_shentsize,
        e_shnum,
        _e_shstrndx,
    ) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)

    if e_type != ET_EXEC:
        raise ElfError(f"ELF_NOT_ET_EXEC (e_type={e_type})")
    if e_machine != EM_AARCH64:
        raise ElfError(f"ELF_NOT_AARCH64 (e_machine={e_machine})")
    if e_entry >= LO55_LIMIT:
        raise ElfError(f"ELF_ENTRY_ABOVE_LO55 (0x{e_entry:x})")
    if e_phnum > 0 and e_phentsize != 56:
        raise ElfError(f"ELF_BAD_PHENTSIZE ({e_phentsize})")
    if e_shnum > 0 and e_shentsize != 64:
        raise ElfError(f"ELF_BAD_SHENTSIZE ({e_shentsize})")

    phdrs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        if off + 56 > len(data):
            raise ElfError("ELF_TRUNCATED_PHDR")
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = (
            struct.unpack_from("<IIQQQQQQ", data, off)
        )
        if p_type == PT_INTERP:
            raise ElfError("ELF_FORBIDDEN_PT_INTERP")
        if p_type == PT_DYNAMIC:
            raise ElfError("ELF_FORBIDDEN_PT_DYNAMIC")
        if p_type not in ALLOWED_PTYPES:
            raise ElfError(f"ELF_UNEXPECTED_PTYPE (p_type=0x{p_type:x})")
        if p_type == PT_GNU_STACK:
            if (p_flags & ~(PF_R | PF_W | PF_X)) != 0:
                raise ElfError(f"ELF_UNKNOWN_PFLAGS (flags=0x{p_flags:x})")
            if p_flags & PF_X:
                raise ElfError("ELF_EXEC_GNU_STACK")
        if p_type == PT_LOAD:
            if (p_flags & ~(PF_R | PF_W | PF_X)) != 0:
                raise ElfError(f"ELF_UNKNOWN_PFLAGS (flags=0x{p_flags:x})")
            if (p_flags & PF_W) and (p_flags & PF_X):
                raise ElfError(f"ELF_WX_VIOLATION (vaddr=0x{p_vaddr:x})")
            if p_memsz < p_filesz:
                raise ElfError(f"ELF_MEMSZ_LT_FILESZ (vaddr=0x{p_vaddr:x})")
            if (p_vaddr % PAGE_SIZE) != (p_offset % PAGE_SIZE):
                raise ElfError(
                    f"ELF_LOAD_PAGE_INCONGRUENT (vaddr=0x{p_vaddr:x} offset=0x{p_offset:x})"
                )
            if p_vaddr + p_memsz >= LO55_LIMIT:
                raise ElfError(f"ELF_VADDR_ABOVE_LO55 (end=0x{p_vaddr + p_memsz:x})")
            if p_offset + p_filesz > len(data):
                raise ElfError("ELF_SEGMENT_OUT_OF_FILE")
            phdrs.append(
                {
                    "flags": p_flags,
                    "offset": p_offset,
                    "vaddr": p_vaddr,
                    "paddr": p_paddr,
                    "filesz": p_filesz,
                    "memsz": p_memsz,
                    "align": p_align,
                }
            )

    if len(phdrs) != 2:
        raise ElfError(f"ELF_EXPECTED_TWO_PT_LOAD (got {len(phdrs)})")

    sorted_loads = sorted(phdrs, key=lambda s: s["vaddr"])
    for a, b in zip(sorted_loads, sorted_loads[1:]):
        if a["vaddr"] + a["memsz"] > b["vaddr"]:
            raise ElfError("ELF_OVERLAPPING_PT_LOAD")
        a_page_end = ((a["vaddr"] + a["memsz"] + PAGE_SIZE - 1) // PAGE_SIZE) * PAGE_SIZE
        b_page_start = (b["vaddr"] // PAGE_SIZE) * PAGE_SIZE
        if a_page_end > b_page_start:
            raise ElfError("ELF_SEGMENTS_SHARE_PAGE")

    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        if off + 64 > len(data):
            raise ElfError("ELF_TRUNCATED_SHDR")
        sh = struct.unpack_from("<IIQQQQIIQQ", data, off)
        shdrs.append(
            {
                "name": sh[0],
                "type": sh[1],
                "flags": sh[2],
                "addr": sh[3],
                "offset": sh[4],
                "size": sh[5],
                "link": sh[6],
                "entsize": sh[9],
            }
        )

    syms: dict[str, int] = {}
    for sh in shdrs:
        if sh["type"] == SHT_SYMTAB and sh["entsize"] >= 24:
            if sh["link"] >= len(shdrs):
                raise ElfError("ELF_BAD_SYMTAB_LINK")
            if sh["offset"] + sh["size"] > len(data):
                raise ElfError("ELF_SYMTAB_OUT_OF_FILE")
            strtab = shdrs[sh["link"]]
            if strtab["offset"] + strtab["size"] > len(data):
                raise ElfError("ELF_STRTAB_OUT_OF_FILE")
            str_bytes = data[strtab["offset"] : strtab["offset"] + strtab["size"]]
            count = sh["size"] // sh["entsize"]
            for j in range(count):
                soff = sh["offset"] + j * sh["entsize"]
                if soff + 24 > len(data):
                    raise ElfError("ELF_SYM_OUT_OF_FILE")
                st_name, _st_info, _st_other, _st_shndx, st_value, _st_size = (
                    struct.unpack_from("<IBBHQQ", data, soff)
                )
                if st_name < len(str_bytes):
                    end = str_bytes.find(b"\x00", st_name)
                    name = str_bytes[st_name : end if end != -1 else len(str_bytes)].decode(
                        "utf-8", errors="replace"
                    )
                    if name:
                        syms[name] = st_value

    return {"entry": e_entry, "loads": phdrs, "syms": syms}


def read_seg_vaddr(data: bytes, seg: dict, vaddr: int, length: int) -> bytes:
    if seg["vaddr"] <= vaddr and vaddr + length <= seg["vaddr"] + seg["filesz"]:
        foff = seg["offset"] + (vaddr - seg["vaddr"])
        return data[foff : foff + length]
    raise ElfError(f"ELF_VADDR_UNMAPPED_IN_SEG (0x{vaddr:x}+{length})")


def check_padding_only(buf: bytes) -> None:
    if len(buf) % 4 != 0:
        raise ElfError(f"ELF_PADDING_NOT_WORD_ALIGNED (len={len(buf)})")
    for i in range(0, len(buf), 4):
        w = buf[i : i + 4]
        if w != ARM64_UDF0 and w != ARM64_NOP:
            raise ElfError(f"ELF_UNVERIFIED_PADDING_WORD (off=0x{i:x} word={w.hex()})")


def check_no_svc0(buf: bytes, label: str) -> None:
    if len(buf) % 4 != 0:
        raise ElfError(f"ELF_CODE_NOT_WORD_ALIGNED ({label}: len={len(buf)})")
    for i in range(0, len(buf), 4):
        if buf[i : i + 4] == ARM64_SVC0:
            raise ElfError(f"ROGUE_SVC0_DETECTED ({label} off=0x{i:x})")


def verify_kernel_elf(
    elf_path: Path,
    theorem_veneers: bytes,
    theorem_code: bytes,
    theorem_shim: bytes,
    theorem_data: bytes,
    layout: dict[str, int],
    baremetal: bool = False,
) -> dict:
    if len(theorem_code) == 0:
        raise ElfError("EMPTY_PANCAKE_CODE")
    if len(theorem_code) > MAX_ZERO_GC_CODE_BYTES:
        raise ElfError(
            f"ZERO_GC_CODE_SIZE_EXCEEDED ({len(theorem_code)} > {MAX_ZERO_GC_CODE_BYTES})"
        )

    data = elf_path.read_bytes()
    elf = parse_elf64(data)
    loads = elf["loads"]

    exec_segs = [s for s in loads if s["flags"] == (PF_R | PF_X)]
    data_segs = [s for s in loads if s["flags"] == (PF_R | PF_W)]
    if len(exec_segs) != 1 or len(data_segs) != 1:
        raise ElfError(f"ELF_EXPECTED_1_RX_1_RW (rx={len(exec_segs)} rw={len(data_segs)})")
    rx = exec_segs[0]
    rw = data_segs[0]

    if baremetal:
        if rx["paddr"] != rx["vaddr"] or rw["paddr"] != rw["vaddr"]:
            raise ElfError(
                f"ELF_BAREMETAL_PADDR_MISMATCH (rx p=0x{rx['paddr']:x}/v=0x{rx['vaddr']:x} "
                f"rw p=0x{rw['paddr']:x}/v=0x{rw['vaddr']:x})"
            )

    t_begin = layout["veneers_base"]
    c_main = layout["cake_main"]
    cb_begin = layout["cb_begin"]
    s_start = layout["shim_base"]
    s_end = layout["shim_end"]
    cml_heap = layout["cml_heap"]
    bm_begin = layout["cake_bitmaps"]
    bm_end = layout["bm_buf_end"]
    pan_heap = layout["pan_heap"]
    pan_stack = layout["pan_stack"]
    pan_stackend = layout["pan_stackend"]

    if not (cml_heap < bm_begin <= bm_end <= pan_heap < pan_stack < pan_stackend):
        raise ElfError("ELF_RW_LAYOUT_ORDER_INVALID")
    if rw["vaddr"] > cml_heap or rw["vaddr"] + rw["memsz"] < pan_stackend:
        raise ElfError(
            f"ELF_RW_BOUNDS_UNCOVERED (rw=[0x{rw['vaddr']:x},0x{rw['vaddr']+rw['memsz']:x}) "
            f"need=[0x{cml_heap:x},0x{pan_stackend:x}))"
        )
    if not baremetal:
        rx_tmp = layout["rx_tmp"]
        if not (bm_end <= rx_tmp and rx_tmp + layout["frame_bytes"] <= pan_heap):
            raise ElfError("ELF_RX_TMP_BOUNDS_INVALID")

    if elf["entry"] != s_start:
        raise ElfError(f"ELF_ENTRY_MISMATCH (got 0x{elf['entry']:x} != expected 0x{s_start:x})")
    if rx["vaddr"] != t_begin or rx["filesz"] != rx["memsz"]:
        raise ElfError("ELF_RX_BOUNDS_MISMATCH")
    if rx["vaddr"] + rx["memsz"] != s_end:
        raise ElfError(
            f"ELF_RX_END_MISMATCH (got 0x{rx['vaddr'] + rx['memsz']:x} != 0x{s_end:x})"
        )
    if c_main - t_begin != len(theorem_veneers):
        raise ElfError("VENEERS_LEN_MISMATCH")
    if cb_begin - c_main != len(theorem_code):
        raise ElfError("CODE_LEN_MISMATCH")
    if s_end - s_start != len(theorem_shim):
        raise ElfError("SHIM_LEN_MISMATCH")
    if bm_end - bm_begin != len(theorem_data):
        raise ElfError("DATA_LEN_MISMATCH")

    elf_veneers = read_seg_vaddr(data, rx, t_begin, len(theorem_veneers))
    elf_code = read_seg_vaddr(data, rx, c_main, len(theorem_code))
    elf_pad = read_seg_vaddr(data, rx, cb_begin, s_start - cb_begin)
    elf_shim = read_seg_vaddr(data, rx, s_start, len(theorem_shim))
    elf_data = read_seg_vaddr(data, rw, bm_begin, len(theorem_data))

    if elf_veneers != theorem_veneers:
        raise ElfError("VENEER_BYTE_MISMATCH")
    if elf_code != theorem_code:
        raise ElfError("CODE_BYTE_MISMATCH")
    check_padding_only(elf_pad)
    if elf_shim != theorem_shim:
        raise ElfError("SHIM_BYTE_MISMATCH")
    if elf_data != theorem_data:
        raise ElfError("DATA_BYTE_MISMATCH")

    # Zero rogue svc #0 in Pancake code (and zero svc #0 anywhere in bare-metal!)
    check_no_svc0(elf_veneers, "veneers")
    check_no_svc0(elf_code, "pancake_code")
    if baremetal:
        check_no_svc0(elf_shim, "baremetal_shim")

    verified_exec = len(elf_veneers) + len(elf_code) + len(elf_pad) + len(elf_shim)
    gap = rx["memsz"] - verified_exec
    if gap != 0:
        raise ElfError(f"UNVERIFIED_EXEC_GAP ({gap} bytes)")

    return {
        "exec_bytes_total": rx["memsz"],
        "veneers_bytes": len(elf_veneers),
        "code_bytes": len(elf_code),
        "padding_bytes": len(elf_pad),
        "shim_bytes": len(elf_shim),
        "data_bytes": len(elf_data),
        "unverified_exec_gap_bytes": gap,
    }
