/*
 * hol2pan Zero-OS Bare-Metal ARM64 EL1 Linker Script (QEMU virt RAM 0x40000000)
 *
 * ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC.
 * Boots directly from CPU EL1 reset at _start = 0x40020000 via QEMU -M virt -kernel.
 *
 * Physical Memory Map:
 *   0x09000000 .. 0x09001000  ARM PL011 UART0 MMIO (UARTDR=+0x00, UARTFR=+0x18, UARTCR=+0x30)
 *   0x40000000 .. 0x400000B0  Pancake veneers (cml_main + ffisend64 + ffirecv64 + install + exit)
 *   0x400000B0 .. 0x400040B0  Zero-GC Pancake ARM64 code (STRICT <= 16,384 B cap!)
 *   0x400040B0 .. 0x40020000  Verified zero-gap padding (ARM64 UDF#0 only)
 *   0x40020000 .. 0x40020154  Bare-metal EL1 Reset + PL011 UART0 MMIO shim (_start = 0x40020000, 340 B)
 *   0x40030000 .. 0x40040000  cml_{heap,stack,stackend} + minimal bitmaps
 *   0x40040000 .. 0x40040040  pan_rx_tmp (64 B scratch)
 *   0x40050000 .. 0x40090000  pan_heap (256 KiB static BaseAddr workspace)
 *   0x40090000 .. 0x400D0000  pan_stack .. pan_stackend (256 KiB stack)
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
    . = 0x40000000;

    .text : ALIGN(0x10000)
    {
        PROVIDE(pan_text_start = .);
        *(.text)
        ASSERT(. <= 0x20000, "Pancake bare-metal code slot exceeded guard boundary before _start=0x40020000");
        . = 0x20000;
        *(.text.shim)
        PROVIDE(pan_text_end = .);
    } :text =0x00000000

    . = 0x40030000;

    .data : ALIGN(0x10000)
    {
        PROVIDE(pan_data_start = .);
        *(.data)
        *(.rodata*)
        ASSERT(. <= 0x10000, "Pancake bare-metal data exceeded 64 KB slot before 0x40040000");
        PROVIDE(pan_data_end = .);
    } :data

    . = 0x40040000;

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
