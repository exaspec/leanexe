# Specializing a word expression to a Linux executable

Use this pattern to prove a property for all inputs when each executable has its arguments fixed at generation time. Reduce the Wasm body to one expression in parameter indices before substituting any values. A single kernel check then establishes the shape of the expression for every input.

In `x86/DirectX86/Simulation.lean`, `LeanExe.X86.step_exec` relates one accepted instruction to the evaluation of the whole operand stack. Keep the stack arbitrary for the induction in `LeanExe.X86.lowerBody_exec`. Reverse the caller's argument list only at the boundary in `LeanExe.X86.lower_run`. In the body, the first argument occupies local zero and the head of the operand stack is the right operand of subtraction.

Different immediates can yield encodings of different lengths. For a uniform existence proof use `LeanExe.X86.emit_some` in `x86/DirectX86/Size.lean` and reduce the instruction count. Its bound follows from the encoder's length check in `LeanExe.X86.encoded_length` in the same file. Use the resulting emission equality with `LeanExe.X86.emit_correct` in `x86/DirectX86/Linux.lean` for the process theorem.

For an executable on disk, first establish the emission equality with `LeanExe.X86.of_fileOk` in `x86/DirectX86/File.lean`. It uses `LeanExe.FileNat.natOfBytesPaired_eq` for the number and `LeanExe.FileNat.byteAt_natOfBytes` to recover each byte within the checked length. Checking the number alone misses appended zero bytes. See also [the entry on image files](../image-file-checks/README.md).
