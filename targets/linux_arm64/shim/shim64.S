/*
 * hol2pan Zero-GC Raw Linux AArch64 64-Byte Frame Syscall & Startup Shim
 * (Zero libc, Zero C, Zero GC, Fixed _start = 0x00420000, 110 words = 440 bytes)
 *
 * Strictly 3 Linux AArch64 syscalls:
 *   __NR_read       = 63 (fd 0, stdin)
 *   __NR_write      = 64 (fd 1, stdout)
 *   __NR_exit_group = 94
 */

.section .text.shim, "ax", @progbits
.p2align 2

.globl _start
.type _start, @function
_start:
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

    b       cml_main
.size _start, . - _start

.globl ffirecv64
.type ffirecv64, @function
ffirecv64:
    cmp     x3, #65
    b.lo    .Lrecv_ret
    mov     x9, x2
    adrp    x10, pan_rx_tmp
    add     x10, x10, :lo12:pan_rx_tmp
    mov     x11, #64
.Lrecv_loop:
    cbz     x11, .Lrecv_ok
    mov     x0, #0
    mov     x1, x10
    mov     x2, x11
    mov     x8, #63
    svc     #0
    cmn     x0, #4
    b.eq    .Lrecv_loop
    cmp     x0, #0
    b.le    .Lrecv_err
    add     x10, x10, x0
    sub     x11, x11, x0
    b       .Lrecv_loop
.Lrecv_ok:
    adrp    x12, pan_rx_tmp
    add     x12, x12, :lo12:pan_rx_tmp
    mov     x11, #0
.Lrecv_copy:
    ldrb    w10, [x12, x11]
    add     x11, x11, #1
    strb    w10, [x9, x11]
    cmp     x11, #64
    b.lo    .Lrecv_copy
    strb    wzr, [x9]
    ret
.Lrecv_err:
    mov     w12, #1
    strb    w12, [x9]
.Lrecv_ret:
    ret
.size ffirecv64, . - ffirecv64

.globl ffisend64
.type ffisend64, @function
ffisend64:
    cmp     x3, #65
    b.lo    .Lsend_ret
    mov     x9, x2
    add     x10, x2, #1
    mov     x11, #64
.Lsend_loop:
    cbz     x11, .Lsend_ok
    mov     x0, #1
    mov     x1, x10
    mov     x2, x11
    mov     x8, #64
    svc     #0
    cmn     x0, #4
    b.eq    .Lsend_loop
    cmp     x0, #0
    b.le    .Lsend_err
    add     x10, x10, x0
    sub     x11, x11, x0
    b       .Lsend_loop
.Lsend_ok:
    strb    wzr, [x9]
    ret
.Lsend_err:
    mov     w12, #1
    strb    w12, [x9]
.Lsend_ret:
    ret
.size ffisend64, . - ffisend64

.globl cml_exit
.type cml_exit, @function
cml_exit:
    cbz     x0, .Lexit_go
    mov     x0, #1
.Lexit_go:
    mov     x8, #94
    svc     #0
.Lexit_trap:
    b       .Lexit_trap
.size cml_exit, . - cml_exit

/*
 * cml_install: Overlap-safe byte copy with immutable shim/veneer guard.
 * Preserves [0x00400000, 0x004000B0) and [0x00420000, 0x00420200), writes
 * x1 bytes from [x0] to [x2], returns x0 = x2. Zero SVC #0.
 */
.globl cml_install
.type cml_install, @function
cml_install:
    cbz     x1, .Linst_done
    movz    x12, #0x0040, lsl #16
    movz    x13, #0x0042, lsl #16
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

.globl pan_shim_end
pan_shim_end:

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
