/*
 * hol2pan Zero-OS Bare-Metal ARM64 EL1 Reset & PL011 UART0 MMIO Shim
 * (ZERO Linux, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC, _start = 0x40020000)
 *
 * PL011 UART0 MMIO on QEMU virt (base = 0x09000000):
 *   UARTDR (0x09000000): Data Register (read = RX byte, write = TX byte)
 *   UARTFR (0x09000018): Flag Register (bit 4 = RXFE, bit 5 = TXFF)
 *   UARTCR (0x09000030): Control Register (0x0301 = UARTEN | TXE | RXE)
 *
 * Exact 64-word (256-byte) bare-metal shim layout at 0x40020000 .. 0x40020100.
 */

.section .text.shim, "ax", @progbits
.p2align 2

.globl _start
.type _start, @function
_start:
    /* 1. Initialize EL1 stack pointer (16-byte aligned top of pan_stackend = 0x400D0000) */
    adrp    x0, pan_stackend
    add     x0, x0, :lo12:pan_stackend
    add     sp, x0, #0

    /* 2. Enable PL011 UART0 (UARTEN=1, TXE=1, RXE=1 -> 0x0301 at 0x09000030) */
    movz    x2, #0x0900, lsl #16
    movz    w3, #0x0301
    str     w3, [x2, #0x30]

    /* 3. Populate CakeML/Pancake static memory region descriptors */
    adrp    x0, pan_heap
    add     x0, x0, :lo12:pan_heap
    adrp    x1, cml_heap
    add     x1, x1, :lo12:cml_heap
    str     x0, [x1]

    adrp    x0, pan_stack
    add     x0, x0, :lo12:pan_stack
    adrp    x1, cml_stack
    add     x1, x1, :lo12:cml_stack
    str     x0, [x1]

    adrp    x0, pan_stackend
    add     x0, x0, :lo12:pan_stackend
    adrp    x1, cml_stackend
    add     x1, x1, :lo12:cml_stackend
    str     x0, [x1]

    /* 4. Jump to verified zero-GC Pancake cml_main (0x40000000) */
    b       cml_main
.size _start, . - _start

/*
 * ffirecv64: Poll PL011 UART0 RX FIFO for 64 raw bytes into [x2+1 .. x2+64].
 * Writes status byte 0 to [x2] on completion. Zero SVC #0.
 */
.globl ffirecv64
.type ffirecv64, @function
ffirecv64:
    cmp     x3, #65
    b.lo    .Lbm_recv_ret
    mov     x9, x2
    movz    x10, #0x0900, lsl #16
    mov     x11, #1
.Lbm_rx_wait:
    ldr     w12, [x10, #0x18]
    tbnz    w12, #4, .Lbm_rx_wait
    ldr     w12, [x10, #0x00]
    strb    w12, [x9, x11]
    add     x11, x11, #1
    cmp     x11, #65
    b.lo    .Lbm_rx_wait
    strb    wzr, [x9]
.Lbm_recv_ret:
    ret
.size ffirecv64, . - ffirecv64

/*
 * ffisend64: Transmit 64 raw bytes from [x2+1 .. x2+64] to PL011 UART0 TX FIFO.
 * Writes status byte 0 to [x2] on completion. Zero SVC #0.
 */
.globl ffisend64
.type ffisend64, @function
ffisend64:
    cmp     x3, #65
    b.lo    .Lbm_send_ret
    mov     x9, x2
    movz    x10, #0x0900, lsl #16
    mov     x11, #1
.Lbm_tx_wait:
    ldr     w12, [x10, #0x18]
    tbnz    w12, #5, .Lbm_tx_wait
    ldrb    w12, [x9, x11]
    str     w12, [x10, #0x00]
    add     x11, x11, #1
    cmp     x11, #65
    b.lo    .Lbm_tx_wait
    strb    wzr, [x9]
.Lbm_send_ret:
    ret
.size ffisend64, . - ffisend64

/*
 * cml_exit / cml_install: Bare-metal deterministic halt spin (ZERO SVC #0).
 */
.globl cml_exit
.type cml_exit, @function
cml_exit:
.Lbm_exit_halt:
    b       .Lbm_exit_halt
.size cml_exit, . - cml_exit

/*
 * cml_install: Zero-SVC overlap-safe byte copy with immutable shim/veneer guard.
 * Preserves [0x40000000, 0x400000B0) and [0x40020000, 0x40020200), writes
 * x1 bytes from [x0] to [x2], returns x0 = x2. Zero SVC #0, zero UART TX.
 */
.globl cml_install
.type cml_install, @function
cml_install:
    cbz     x1, .Linst_done
    movz    x12, #0x4000, lsl #16
    movz    x13, #0x4002, lsl #16
    sub     x9, x2, x0
    cmp     x9, x1
    b.lo    .Linst_back
    mov     x9, #0
.Linst_fwd:
    ldrb    w10, [x0, x9]
    add     x11, x2, x9
    sub     x14, x11, x12
    cmp     x14, #0xB0
    b.lo    .Linst_fwd_next
    sub     x14, x11, x13
    cmp     x14, #0x200
    b.lo    .Linst_fwd_next
    strb    w10, [x11]
.Linst_fwd_next:
    add     x9, x9, #1
    cmp     x9, x1
    b.lo    .Linst_fwd
    b       .Linst_done
.Linst_back:
    mov     x9, x1
.Linst_bwd:
    sub     x9, x9, #1
    ldrb    w10, [x0, x9]
    add     x11, x2, x9
    sub     x14, x11, x12
    cmp     x14, #0xB0
    b.lo    .Linst_bwd_next
    sub     x14, x11, x13
    cmp     x14, #0x200
    b.lo    .Linst_bwd_next
    strb    w10, [x11]
.Linst_bwd_next:
    cbnz    x9, .Linst_bwd
.Linst_done:
    mov     x0, x2
    ret
.size cml_install, . - cml_install

.globl pan_baremetal_shim_end
pan_baremetal_shim_end:

.section .bss
.p2align 4
.globl pan_rx_tmp
pan_rx_tmp:
    .space  64

.p2align 16
.globl pan_heap
pan_heap:
    .space  262144
.globl pan_stack
pan_stack:
    .space  262144
.globl pan_stackend
pan_stackend:
