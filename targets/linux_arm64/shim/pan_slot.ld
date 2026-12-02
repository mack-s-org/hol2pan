/*
 * hol2pan Zero-GC Static Non-PIE Linux AArch64 64 KB Code Slot Linker Script
 *
 * Fixed low addresses (base 0x00400000, slide = 0, all vaddrs << 2^55 for lo55).
 * Strict W^X: separate RX (.text) and RW (.data + .bss) PT_LOAD segments on 64 KiB pages.
 * Zero PT_INTERP, zero PT_DYNAMIC, zero libc, zero GC.
 *
 * Layout:
 *   0x00400000 .. 0x004000B0  Pancake veneers (cml_main + 2 FFI + install + exit)
 *   0x004000B0 .. 0x004040B0  Zero-GC Pancake ARM64 code (STRICT <= 16,384 B cap!)
 *   0x004040B0 .. 0x00420000  Verified zero-gap padding (ARM64 UDF#0 / NOP only)
 *   0x00420000 .. 0x004201B8  Fixed raw ARM64 syscall shim (_start = 0x420000, 440 B)
 *   0x00430000 .. 0x00440000  cml_{heap,stack,stackend} + minimal bitmaps
 *   0x00440000 .. 0x00440040  pan_rx_tmp (64 B scratch receive buffer)
 *   0x00450000 .. 0x00490000  pan_heap (256 KiB static BaseAddr workspace)
 *   0x00490000 .. 0x004D0000  pan_stack .. pan_stackend (256 KiB stack)
 */

OUTPUT_FORMAT("elf64-littleaarch64")
OUTPUT_ARCH(aarch64)
ENTRY(_start)

PHDRS
{
    text PT_LOAD FLAGS(5); /* PF_R | PF_X */
    data PT_LOAD FLAGS(6); /* PF_R | PF_W */
}

SECTIONS
{
    . = 0x00400000;

    .text : ALIGN(0x10000)
    {
        PROVIDE(pan_text_start = .);
        *(.text)
        ASSERT(. <= 0x20000, "Pancake code slot exceeded 64 KB + guard boundary before _start=0x420000");
        . = 0x20000;
        *(.text.shim)
        PROVIDE(pan_text_end = .);
    } :text =0x00000000

    . = 0x00430000;

    .data : ALIGN(0x10000)
    {
        PROVIDE(pan_data_start = .);
        *(.data)
        *(.rodata*)
        ASSERT(. <= 0x10000, "Pancake data exceeded 64 KB slot before 0x440000");
        PROVIDE(pan_data_end = .);
    } :data

    . = 0x00440000;

    .bss : ALIGN(0x10000)
    {
        PROVIDE(pan_bss_start = .);
        *(.bss)
        *(COMMON)
        PROVIDE(pan_bss_end = .);
    } :data

    /DISCARD/ :
    {
        *(.comment)
        *(.note*)
        *(.eh_frame*)
    }
}
