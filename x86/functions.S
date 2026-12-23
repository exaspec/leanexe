/* Link the bytes emitted by Function.lean into the native regression test. */
.text
.macro function name
.p2align 4
.globl x86_\name
.type x86_\name, @function
x86_\name:
.incbin "build/x86/\name\().bin"
.size x86_\name, .-x86_\name
.endm

function poly
function sq
function sumSq
function clamp

.section .note.GNU-stack,"",@progbits
