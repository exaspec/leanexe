# Specializing a word expression to a Linux executable

Use this pattern to prove a property for all inputs when each executable has its arguments fixed at generation time. Reduce the Wasm body to one expression in parameter indices before substituting any values. A single kernel check then establishes the shape of the expression for every input.

In `x86/DirectX86/Simulation.lean`, `LeanExe.X86.step_exec` relates one accepted instruction to the evaluation of the whole operand stack. Keep the stack arbitrary for the induction in `LeanExe.X86.lowerBody_exec`. Reverse the caller's argument list only at the boundary in `LeanExe.X86.lower_run`. In the body, the first argument occupies local zero and the head of the operand stack is the right operand of subtraction.

Different immediates can yield encodings of different lengths. For a uniform existence proof use `LeanExe.X86.emit_some` in `x86/DirectX86/Size.lean` and reduce the instruction count. Its bound follows from the encoder's length check in `LeanExe.X86.encoded_length` in the same file. Use the resulting emission equality with `LeanExe.X86.emit_correct` in `x86/DirectX86/Linux.lean` for the process theorem.

For an executable on disk, first establish the emission equality with `LeanExe.X86.of_fileOk` in `x86/DirectX86/File.lean`. It uses `LeanExe.FileNat.natOfBytesPaired_eq` for the number and `LeanExe.FileNat.byteAt_natOfBytes` to recover each byte within the checked length. Checking the number alone misses appended zero bytes. See also [the entry on image files](../image-file-checks/README.md).

## Composition at a common call

In `x86/DirectX86/Composition.lean`, `LeanExe.X86.result_of_runs` combines the generated scalar call theorem with a simulation that succeeds at all fuels of the form `fuel + extra + 1`. Use the source threshold as `fuel`. Both proofs then describe the same Talos result, including when the source theorem alone permits a trap. `LeanExe.X86.fromWasm_of_pure` in `x86/DirectX86/DriverProof.lean` supplies this composition for decoded exports.

For a nested decision, `LeanExe.X86.Decision.parse_ok` in `x86/DirectX86/Decision.lean` recovers the exact body and bounds its depth by the scratch space. `LeanExe.X86.Decision.code_exec` in `x86/DirectX86/DecisionRun.lean` uses the depth for the fuel bound. The first arm follows the false comparison because the compiler tested the extended comparison for zero. Keep the modified scratch words existential and recover the parameter prefix after each arm.

For a direct call, apply the [stack-tail lemma](../direct-call-stack-tail/README.md) after evaluating the argument prefix in reverse parameter order. `LeanExe.X86.inlineCall_exec` in `x86/DirectX86/InlineRun.lean` rewrites the prefix and suffix back to the entire caller stack with `List.take_append_drop`. The second call in `LeanExe.X86.SumSq.correct` in `x86/DirectX86/SumSq.lean` needs the result of the first call to survive.

## Quantifier order for runtime inputs

Use `LeanExe.X86.Runtime.emitted_of_isSome` in `x86/DirectX86/RuntimeCorrect.lean` to choose the instruction sequence before quantifying over input words. `LeanExe.X86.Runtime.computes_of_pure` in that file supplies the body theorem from the generated call theorem. In `x86/DirectX86/RuntimeProof.lean`, `LeanExe.X86.Runtime.body_correct` generalizes the current registers, stack and continuation during induction. Keep the entry registers fixed to reuse each parameter after evaluating the other operand. For a concrete application see `LeanExe.X86.Poly.runtime` in `x86/DirectX86/RuntimeExamples.lean`. This technique proves the body under the program logic's stack and code premises. For the return step apply `LeanExe.X86.Runtime.returns_of_computes` from `x86/DirectX86/Return.lean`.

## Return to a verified caller

`LeanExe.X86.Runtime.nearReturn` in `x86/DirectX86/Return.lean` uses the ordinary user-mode premise to rule out an active shadow stack. Supply the aligned readable slot and low target, load the slot, advance RSP and use the jump rule. The final stack adjustment by zero is an update of a register table. Use table extensionality to remove it. `LeanExe.X86.Runtime.returnTo` takes the read permission from the nonempty stack invariant and the low address from the file size bound. The continuation needs its own code suffix and the caller's stack below the saved address.

For whole modules, `LeanExe.X86.Native.selected_correct` in that file gives the Talos simulation and body theorem for any successful register selection. The standalone function ends with the proved near return. The module compiler puts its own epilogue after the same body. Check selection at the source module first and compare the actual object bytes separately.

## Decoding the complete text section

`LeanExe.X86.Native.scanOne_ok` in `x86/DirectX86/ObjectProof.lean` generalizes the start offset while inducting on the parser, producing a consumed prefix, the remaining suffix, and an exact length. In `LeanExe.X86.Native.walk_ok` the length and strict progress exclude an empty prefix. Induct on the scan fuel with arbitrary marks and offset. `LeanExe.X86.Native.Object.compileObject_decoded` then extracts the decoded module, image and descriptor from successful compilation. The theorem certifies an instruction partition after all code patching. Execution needs separate semantic arguments.
