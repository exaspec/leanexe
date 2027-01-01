    .text
    .p2align 6
    .global register_loop
    .type register_loop, %function
register_loop:
    .incbin "build/registers/register.bin"
    .size register_loop, .-register_loop

#ifdef __aarch64__
    .p2align 6
    .global compiled_text
    .type compiled_text, %function
compiled_text:
    .incbin "build/registers/compiled.bin"
    .size compiled_text, .-compiled_text
    brk #0

    .p2align 4
    .global compiled_loop
    .type compiled_loop, %function
compiled_loop:
    stp x18, x30, [sp, #-16]!
    adrp x17, loop_area
    add x17, x17, :lo12:loop_area
    sub x18, sp, #384
    bl compiled_text
    ldp x18, x30, [sp], #16
    ret
    .size compiled_loop, .-compiled_loop
#endif
    .section .note.GNU-stack,"",%progbits
