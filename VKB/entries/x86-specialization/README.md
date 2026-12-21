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

`LeanExe.X86.Runtime.nearReturn` in `x86/DirectX86/NearReturn.lean` uses the ordinary user-mode premise to rule out an active shadow stack. Supply the aligned readable slot and low target, load the slot, advance RSP and use the jump rule. The final stack adjustment by zero is an update of a register table. Use table extensionality to remove it. `LeanExe.X86.Runtime.returnTo` takes the read permission from the nonempty stack invariant and the low address from the file size bound. The continuation needs its own code suffix and the caller's stack below the saved address.

For whole modules, `LeanExe.X86.Native.selected_correct` in that file gives the Talos simulation and body theorem for any successful register selection. The standalone function ends with the proved near return. The module compiler puts its own epilogue after the same body. Check selection at the source module first and compare the actual object bytes separately.

## Decoding the complete text section

`LeanExe.X86.Native.scanOne_ok` in `x86/DirectX86/ObjectProof.lean` generalizes the start offset while inducting on the parser, producing a consumed prefix, the remaining suffix, and an exact length. In `LeanExe.X86.Native.walk_ok` the length and strict progress exclude an empty prefix. Induct on the scan fuel with arbitrary marks and offset. `LeanExe.X86.Native.Object.compileObject_decoded` then extracts the decoded module, image and descriptor from successful compilation. The theorem certifies an instruction partition after all code patching. Execution needs separate semantic arguments.

For instruction boundaries, strengthen the induction as in `LeanExe.X86.Native.walk_starts`. Only a mark that was absent on input and present on output needs a proof. For the current instruction use the empty prefix. For any other mark prepend the current instruction to the prefix obtained by induction. Instantiating with an initially clear array rules out preexisting marks. In `LeanExe.X86.Native.compile_control`, read the signed displacement back from the final bytes so later patches cannot invalidate an earlier recorded fixup. `LeanExe.X86.Native.Object.compiled_control` transfers both facts to the returned ELF text.

## Checking the artifact boundary

In [the ELF writer proof](../../../x86/DirectX86/Artifact.lean), `LeanExe.X86.Native.Object.elf_payload` keeps the header and the table abstract until the byte array appends are associated. This preserves the header as the prefix witness while proving its length separately. `LeanExe.X86.Native.Object.compiled_payload` then recovers the decoded slice of the returned object.

For an object linked into a Linux executable, [the link checker](../../../x86/DirectX86/LinkProof.lean) compares an entire range of little-endian digits at once. `LeanExe.X86.Link.read_byte` factors the range modulus at the requested digit, and `LeanExe.X86.Link.preserved` gives equality at every offset in the range. Check the length along with the number, and resolve the symbol and its load segment. A byte sequence may occur in another function as an inlined copy. [The function file proofs](../../../x86/DirectX86/FunctionFiles.lean) recover a single instruction sequence from selection and the actual files before applying the return proof to arbitrary arguments.

For position-independent register exports with no unresolved external calls, [the module proofs](../../../x86/DirectX86/ModuleFiles.lean) recompile one function with its own labels. Use the descriptor name, index, signature and neighboring entries to bound the comparison. Then compute the location after the prologue and argument loads. `LeanExe.X86.Modules.located` recovers the whole-function and body equalities, and `LeanExe.X86.Modules.Calls.sumSq_computes` applies the all-input proof to the latter. Recompiling this way does not establish the behavior of the frame. For Preview 1 commands, `LeanExe.X86.Command.wired` identifies the stubs and the entry through the linked descriptor, independently of any assumption about execution of the callback.

For a selected module function, [the compiler theorem](../../../x86/DirectX86/SelectedProof.lean) combines a decoded module, successful compilation, the function lookup and the selection equality. `LeanExe.X86.Native.Object.compiled_body` gives the byte interval inside the function, the argument-independent fuel increment, and a common result for Talos and the register continuation. The interval begins after the incoming loads. The caller still has to establish the register inputs.

When a code fragment can be relocated, use [the dispatch rules](../../../x86/DirectX86/Dispatch.lean). `LeanExe.X86.Dispatch.next` uses the current RIP, mapped bytes and a portable encoding to establish fetch before applying an instruction computation rule at the advanced RIP. Prove a postcondition about the full register table and memory, then use `LeanExe.X86.Dispatch.Reaches.halts` to attach a continuation. For a base-plus-offset load through DS, [the load proof](../../../x86/DirectX86/DispatchOps.lean) first equates the two aligned address translations in long mode, then uses the SS load rule. The indirect branch separately needs the tracking check. [The compiler result](../../../x86/DirectX86/ImportProof.lean) applies the rules to all import indices after linking. `LeanExe.X86.Command.Wired.dispatch` instantiates them from the bytes in a linked file.

For larger ELF objects, split the bytes before and after the text. [The object file proofs](../../../x86/DirectX86/ObjectFile.lean) recover the function offsets as witnesses and reconstruct the two remaining intervals from the source. `LeanExe.X86.Link.Reconstructed.install` transfers both payloads to the executable by symbol. `LeanExe.X86.Link.Reconstructed.compileObject` separately requires the image equality. Avoid kernel reduction of long chains of array pushes. Use the list specification and proved compilation rules in [the serializer](../../../x86/DirectX86/Object.lean).

[The multiply-add file](../../../x86/DirectX86/MaddFile.lean) supplies the image equality by projecting the code and entries to lists, checking both with kernel reduction, then using array extensionality. This avoids requiring equality instances for the error or image types. The resulting `LeanExe.X86.Madd.exact_object` feeds the same body-location theorem as a successful general compilation.

[The import proof](../../../x86/DirectX86/HostCall.lean) equates the host selection and argument order by rewriting the index before unfolding the register table. For a 32-bit argument compare only the low bits of its eight-byte slot. Use `LeanExe.X86.Dispatch.import_run` for any residual operand stack. It keeps the distinction among a host return, trap and throw.

Use `LeanExe.X86.Runtime.body_at_peak` with the actual maximum temporary stack height. The binary case keeps the right operand live, and a conditional keeps both alternatives live while evaluating the test. For an unsigned comparison, [the carry proof](../../../x86/DirectX86/Budget.lean) reduces the borrow to the sign bits of the operands and their difference. [The frame rule](../../../x86/DirectX86/FrameProof.lean) checks entry and exit on the same final byte array. For large linked executables, extract just the three short intervals of each function. `LeanExe.X86.Budget.part_eq` transfers this efficient check to the ordinary file-byte definition.

For a stack access with a small displacement, Rattle's preferred encoding may be shorter than the compiler's fixed-width displacement. [The instruction proof](../../../x86/DirectX86/SlotOps.lean) uses membership in the full set of portable encodings. [The lowering proof](../../../x86/DirectX86/SlotLower.lean) splits the state monad at the typed operand boundary and states the code extension as a fold over an arbitrary incoming byte array. Bind the left and right operands to separate stack reads. Check the reversed Wasm stack order with subtraction. [The file theorem](../../../x86/DirectX86/SlotFile.lean) takes untrusted offset suggestions, checks non-overlap and compares each interval with the proved emission. A site theorem supplies a local continuation rule. Reachability and coverage require separate arguments.

To compose a store with a subsequent load, use [the two-block proof](../../../x86/DirectX86/SlotPair.lean). Split the available memory facts into the overwritten word, other operands and the next instruction bytes. Re-establish the overwritten word by the store rule and preserve the others by disjointness. Non-aliasing of the address translation is essential. Use `LeanExe.X86.Dispatch.Reaches.bind` to add instruction counts without assuming that flags are preserved. [The multiply-add rule](../../../x86/DirectX86/SlotPairFile.lean) obtains execution rules for adjacent file intervals with a single symbol lookup.

When subsequent steps can use any local or operand, retain the whole frame. [The cell update rule](../../../x86/DirectX86/Cells.lean) proves the overwritten word readable and writable, preserves all other words and preserves the entire code interval. [The two-instruction rule](../../../x86/DirectX86/FillSlot.lean) applies to a constant or a local read. [The child address proof](../../../x86/DirectX86/RecordSlot.lean) composes three instances with the multiply-add, using a single initial frame and dropping prefixes of the preserved code. [The file proof](../../../x86/DirectX86/RecordFile.lean) checks a nested source path by matching the enclosing constructs before comparing the first five instructions. Check the definition index and the import count separately when using the entry table.

To prove the stack compiler's output on a straight-line region, first use [the loop reduction](../../../x86/DirectX86/PlainList.lean). Its induction abstracts over both the instruction handler and the final match on the iteration state. Apply `LeanExe.X86.Slot.plain_cons` once per operation to carry the actual updated builder. [The record compiler proof](../../../x86/DirectX86/RecordLower.lean) checks the constant byte equality separately before rewriting folds over appends. Reducing the entire loop with a symbolic initial builder exhausted the heartbeat budget even for five instructions.

For a proof that must pass both the compiled bytes and the machine frame to a later block, use [the segment composition rule](../../../x86/DirectX86/Segment.lean) with [its constructors](../../../x86/DirectX86/SegmentOps.lean). Quantifying over the remainder of the source program makes both compiler and interpreter composition a pair of rewrites. [The native rule](../../../x86/DirectX86/Interval.lean) quantifies over the surrounding executable bytes, which avoids rebuilding the frame at each boundary. [The record example](../../../x86/DirectX86/RecordSegment.lean) supplies concrete points between steps. Remove the two operands from a point's type and value stacks before applying the binary constructor and retain the whole word vector, including those operands.

For an all-input test of the ordinary stack translation, use four parameters to bypass the register selector. [The determinant](../../../x86/DirectX86/DetBody.lean) uses two products and subtraction to expose the operand order. Start with an arbitrary vector of frame words, take the first four as the arguments and leave the initial scratch values unconstrained. [The file proof](../../../x86/DirectX86/DetFile.lean) uses [the shared image rule](../../../x86/DirectX86/ImageProof.lean) and projects the segment into a fetched execution interval and a source invocation with the same result.

For nested i64 expressions, [the recursive certificate](../../../x86/DirectX86/StackExpr.lean) checks the encoding and frame constraints before choosing values. In the induction keep the original local words fixed, generalize the starting point and destination, and prove preservation of every earlier word. This supplies both the local relation and the saved left operand when applying the induction hypothesis to the right side. Use `LeanExe.X86.Slot.Expr.correct` when only the result and preservation below it matter.

For a linked function with i64 parameters, no additional locals and one i64 result, [the generic file rule](../../../x86/DirectX86/StackArtifact.lean) computes the prologue length by running the same frame entry routine used by compilation. The one byte comparison covers the body for all inputs. [The invocation proof](../../../x86/DirectX86/StackFunction.lean) adds the import count to the definition index and reverses the argument vector at the caller boundary. The native rule starts after the argument copy.

For System V register saves, index the stack region from its address after both pushes. [The entry rule](../../../x86/DirectX86/FrameSave.lean) writes cell 1 and then cell 0, preserving the return word in cell 2. [The return rule](../../../x86/DirectX86/FrameReturn.lean) reads the three words in increasing address order and leaves the result register alone. Apply `LeanExe.X86.FrameEntry.resume` after proving that the body restored the stack pointer and preserved the saved region. The linked proofs split the already checked frame intervals with exact byte lengths.

For a patched frame immediate, check membership in the portable encodings even if a shorter encoding is possible. `LeanExe.X86.Native.FrameContract.allocate` and `LeanExe.X86.Native.FrameContract.release` use the same size from the checked frame. Offsets in these rules are relative to the 21-byte entry and exit slices.

For an aligned budget field, `LeanExe.X86.UpdateWord.update` needs both read and write permission. Prove the two mappings equal byte by byte and handle both choices of translating the store again. `LeanExe.X86.Budget.debit` and `LeanExe.X86.Budget.credit` also require a CPU profile that excludes saving flags before a store fault. A restart with altered flags is outside the current instruction rule.

`LeanExe.X86.Native.FrameContract.startFrame` composes the six instructions after admission. `LeanExe.X86.Native.FrameContract.admitted` includes the preceding three. Use `LeanExe.X86.Native.FrameContract.finish` to refund the saved charge and return. For `LeanExe.X86.Native.FrameContract.call`, supply an interval from offset 38 to the first of the final 21 bytes. Keep the budget slot disjoint from the saved cells and above both code slices. The interval must preserve the charged budget, saved words and instance pointer, and restore its own stack adjustments. Its postcondition can record the result in memory as well as the status in RAX.

For nested calls, `LeanExe.X86.Execution.opening` records the saved words, stack and argument permissions, and charged balance separately.  Use `LeanExe.X86.Execution.InFrame.travel` for a scratch-only interval.  For `invoke`, `LeanExe.X86.Native.Interval.Seen.invoke` supplies the slot bounds and both linked targets once the labels are known.  `LeanExe.X86.Execution.InFrame.enter` gives the callee entry and a suspended caller.  A callback may change the address space.  `LeanExe.X86.Execution.Paused.resume` recovers the caller's permissions from the reply and proves equality of words below the argument vector.  `LeanExe.X86.Execution.Paused.success` follows the zero status.  `LeanExe.X86.Execution.Paused.failed` propagates a nonzero status through `LeanExe.X86.Execution.InFrame.close` with the callee's final store.

For unrolled frames, `LeanExe.X86.Execution.InFrame.direct` relates the initial parameter and local slots to the source values.  `LeanExe.X86.Native.Interval.Slice.arguments` allows a zero-length input with no vector access.  `LeanExe.X86.Execution.stack_values` converts the operand stack into typed values in stack order and exact words in reverse order.  `LeanExe.X86.Execution.ExactWords.stack` restores a result above a saved tail.  For a defined function the caller needs all 64 bits of each result.  `LeanExe.X86.Execution.InFrame.shortExit` proves this for zero or one result, including the refund.  At an imported function the ABI permits arbitrary upper halves for narrow values.

`LeanExe.X86.Execution.InFrame.startInputs` and `LeanExe.X86.Execution.InFrame.startOutputs` keep the argument vector in R13 while loading the two pointers.  `LeanExe.X86.Execution.InFrame.copyCount` needs a count below 2^32.  On return, `LeanExe.X86.Execution.Allocation.results_apart` separates the stack suffix from the whole caller vector.  Given the copied cells, `LeanExe.X86.Execution.ExactWords.copied` establishes each result word, and `LeanExe.X86.Execution.InFrame.afterOutputs` restores the frame invariant from the bound on writes.

For a group of address translations, `LeanExe.X86.Memory.Reads.of_resolves` records which requests can delay a mapped page fault.  `LeanExe.X86.Memory.Observes.attempt` handles a caught fault, and `LeanExe.X86.Memory.Observes.parallel` allows two request trees to interleave.  `LeanExe.X86.Memory.Batch.read` requires the first element to succeed and keeps the prefix before the first failed later element.  Apply `LeanExe.X86.Memory.Reads.wp` with the restart proof for the saved registers and memory at the start of the group.

For a repeated move, `LeanExe.X86.Memory.String.unaliased` uses all the destination words since the current fetch.  Rattle can check a byte in an earlier batch.  During transfer, `LeanExe.X86.Memory.String.serve_swap` uses the distinct move indices and the absence of a conflicting access to commute two requests.  `LeanExe.X86.Memory.String.reorder_serve` lifts the equality to the scheduler.  The induction in `LeanExe.X86.Memory.String.sem_transfer` can then use sequential word writes even when the machine splits the words into bytes.

`LeanExe.X86.Execution.Sim.Visit.plain` separates the next emitted interval from the continuation and its protected stack.  `LeanExe.X86.Execution.Sim.split_args` gives the arguments in parameter order and retains a typed operand stack below them.  `LeanExe.X86.Native.Interval.Seen.call` recovers the entry by index, including when several functions share a signature.  `LeanExe.X86.Execution.Sim.Visit.call` supplies the callee entry and both continuations.  `LeanExe.X86.Execution.Sim.ContinueAt.resume` uses the words below the first result to restore both the locals and the operand stack.

`LeanExe.X86.Execution.Sim.Callers.budget` adds the charges of all suspended frames to the budget at the current site.  The current activation's charge belongs in the next comparison.  `LeanExe.X86.Execution.Sim.Callers.reject` runs the callee guard on insufficient funds and calls `LeanExe.X86.Execution.Sim.Callers.unwind` with the store at the call.  For a successful import, `LeanExe.X86.Execution.Sim.Callers.imported` leaves the activation list unchanged.  `LeanExe.X86.Execution.Sim.Callers.extend` lifts the nested dispatch to the outer site using containment of the two stack intervals.

`LeanExe.X86.Execution.Sim.bodies` splits the simulation into entry, operations, and result transfer.  `LeanExe.X86.Execution.Sim.Callers.cross` uses the decrease in pending work only on zero-length control transfers.  For code that computes a pure expression before the corresponding Talos steps, each delay in `LeanExe.X86.Execution.Sim.Matched.next` requires an empty request list, proof that the next activation stack fits, and a smaller rank.  `LeanExe.X86.Execution.Sim.FromEntry.move` records reachability even on these steps.

`LeanExe.X86.Execution.Sim.Syntax.checked` lifts a Boolean test over all definition bodies to a property of each reachable operation and result count.  The proof maintains the test on pending instructions, saved branches, and suspended callers.  Use `LeanExe.X86.Execution.Sim.Syntax.Checked.used` for an operation and `LeanExe.X86.Execution.Sim.Syntax.Checked.arity` for a return.  `LeanExe.X86.Execution.Sim.linked` identifies the image in the execution theorem with the bytes and entry table recovered from the files.  The recursive add example uses `LeanExe.X86.RecAdd.direct` and reflected module validity.

For ordinary compilation, `LeanExe.X86.Execution.Sim.compiled_integer` uses the integer syntax test and `LeanExe.X86.Execution.Sim.compiled_fixed` allows floating operations except promotion and demotion.  Both take module validity, decoding, and object generation.  `LeanExe.X86.Execution.Sim.compiler_of_casts` takes two equations for Talos's opaque conversions.  To limit those equations to operations used by a particular module, apply `LeanExe.X86.Execution.Sim.compiled` and `LeanExe.X86.Execution.Sim.BodyRules.of_casts`.  The two fields of `LeanExe.X86.Execution.Sim.Casts` each take an operation-use proof.

`LeanExe.X86.Execution.Sim.BodyRules.all` supplies entry and return for either frame layout.  For a compact entry, `LeanExe.X86.Execution.Sim.Copies.compact` branches on empty parameter and local lists before using `LeanExe.X86.Execution.InFrame.readInputs` and `LeanExe.X86.Execution.InFrame.zeroLocals`.  Each string instruction takes a positive count and preserves the unused suffix of the destination.  At return, `LeanExe.X86.Execution.Sim.Results.all` uses `LeanExe.X86.Execution.Sim.Outputs.many` for two or more results.  `LeanExe.X86.Execution.Sim.Quiet.beforeSegment` composes optional transfers with the nonempty epilogue.

`LeanExe.X86.Execution.Sim.Entry.setup` takes the frame emitted for the function.  Register selection clears the declared locals before entry, preserving the parameters.  `LeanExe.X86.Execution.Sim.stackStart` uses the original locals, initializes the root scope at the result label, and consumes the successful sequence run at depth 4,096.

For a selected register expression, `LeanExe.X86.Execution.Sim.selected_empty` excludes imports.  `LeanExe.X86.Execution.Sim.purePath` retains the saved callers and the call depths of a successful interpreter run.  `LeanExe.X86.Execution.Sim.inlined_live` turns the depth into an activation stack with zero charge for each internal call.  `LeanExe.X86.Execution.Sim.delay` uses that bound for every intermediate step, including a callee return.  `LeanExe.X86.Execution.Sim.Callers.selectedResult` requires the final word and the unchanged guest store.

`LeanExe.X86.Native.Interval.Seen.planned` extracts the register body's byte range from successful emission.  `LeanExe.X86.Execution.context_of_slice` splits the linked text into the prefix, body, and suffix for an interval rule.  `LeanExe.X86.Register.evaluate` retains the direction flag through the tree.  `LeanExe.X86.Execution.Placed.stack_cells` recovers anonymous words below the frame pointer, using the current stack mapping even after a callback.  `LeanExe.X86.Execution.Resident.local` accepts writes in that area and in the frame up to the saved registers.  `LeanExe.X86.Execution.InFrame.register` takes the temporary count from the debit equation.  `LeanExe.X86.Execution.Sim.registerStart` then needs the entry facts and selection alone.

`LeanExe.X86.Native.Interval.Seen.numeric` splits successful numeric emission at the operand loads, scalar code, and result store.  `LeanExe.X86.Execution.Sim.Handles.unary` and `LeanExe.X86.Execution.Sim.Handles.binary` use the operand types to recover canonical words and preserve the rest of the operand stack.  A scalar rule gives the Talos transition and a proof of `LeanExe.X86.Execution.Sim.Calculates` on those words.  `LeanExe.X86.Execution.Sim.Calculates.instr` handles a single instruction with a portable encoding and a `LeanExe.X86.Native.SetsKeepingDF` proof.  For a variable shift, `LeanExe.X86.Slot.ShiftKind.shiftDF` covers both policies for undefined flags.

`LeanExe.X86.Execution.InFrame.jcc` takes the target from the emitted fixup and preserves the flags on both paths.  `LeanExe.X86.Execution.InFrame.materialize` turns a condition into a canonical 0 or 1 with SETcc and MOVZX.  For unsigned division, `LeanExe.X86.Execution.divideWord` requires a zero high word and a nonzero divisor.  `LeanExe.X86.Execution.Sim.Handles.division` uses the branch to establish the divisor premise or enter the shared trap handler.  `LeanExe.X86.Execution.Sim.Handles.integer` applies to every instruction the integer selector accepts.

For an instruction that needs a processor feature, `LeanExe.X86.Execution.InFrame.fetch` uses `LeanExe.X86.Execution.feature_dialect` and the feature test on each core.  Rattle treats the four bits as independent.  A proof of `LeanExe.X86.Execution.SSE.Encoded` for the compiler's dialect can therefore serve at any linked offset.  `LeanExe.X86.Execution.InFrame.vectorOp` preserves the frame through a step whose vector registers or MXCSR may change.

`LeanExe.X86.Execution.SSE.enabled` derives legacy SSE availability from the ordinary system registers.  `LeanExe.X86.Execution.SSE.exceptions` uses the masks to rule out a fault while retaining the raised flags.  For scalar arithmetic, factor the low lane out of the operation first.  `LeanExe.X86.Execution.SSE.runPut` proves the write once for any reported exceptions, and `LeanExe.X86.Execution.SSE.Lane.run` applies it to both precisions.  A direct reduction of the full comparison through the exception report failed at the nested bind.  The separate result of the comparison gives the continuation its flags.  `LeanExe.X86.Execution.InFrame.canonical` then uses the parity bit from the self-comparison to select the canonical NaN.

For a floating-point comparison, `LeanExe.X86.Execution.SSE.represents` relates an unpacked operand to its scaled signed integer and a NaN bit.  Talos evaluates the magnitude formula even for infinity.  `LeanExe.X86.Execution.SSE.infinity_magnitude` computes that value, and `LeanExe.X86.Execution.SSE.finite_bound` proves that every finite magnitude lies below it.  `LeanExe.X86.Execution.SSE.Test.source` derives equality, strict order, and non-strict order across both widths, including unordered inputs and opposite signs of zero.

For scalar arithmetic at both widths, `LeanExe.X86.Execution.SSE.numeric` separates NaN propagation from packing a numeric result.  `LeanExe.X86.Execution.SSE.recode` proves that rounding a ratio to a significand and packing the resulting scaled integer preserves the result even when rounding carries.  `LeanExe.X86.Execution.SSE.shift_div` accounts for the extra shift in the dyadic case.  When a rewrite under a variable bit width unfolds the packer, state the natural-number equality first.  `LeanExe.X86.Execution.SSE.truncate_eq` separates the two widths, and `LeanExe.X86.Execution.SSE.raw_fields` then needs one arithmetic identity for both.

For square roots, `LeanExe.X86.Execution.SSE.sticky_cmp` compares Rattle's numerator with twice an integer by comparing four times the radicand with the integer's square.  `LeanExe.X86.Execution.SSE.sticky_remainder` applies this equivalence at the midpoint above the truncated quotient.  `LeanExe.X86.Execution.SSE.round_root` yields the same ties-to-even result as Talos for every radicand and output shift.  To specialize a format, rewrite the scale, precision, and packing function before reducing the square root, as in `LeanExe.X86.Execution.SSE.magnitude32`.

For scalar conversions, the hypotheses of `LeanExe.X86.Execution.SSE.input_sem`, `LeanExe.X86.Execution.SSE.output_sem`, and `LeanExe.X86.Execution.SSE.scalar_sem` leave the operation on a lane arbitrary.  Specializing the operation after proving each register transfer avoids unfolding floating-point arithmetic inside the exception machinery.  `LeanExe.X86.Execution.SSE.round_bits` gives the output of a numeric conversion that omits the NaN check.  `LeanExe.X86.Execution.Sim.Calculates.promote` and `LeanExe.X86.Execution.Sim.Calculates.demote` give unconditional machine results using integer arithmetic.  The corresponding source steps require equivalences with the interpreter's host operations.

For unsigned 64-bit input at least 2^63, `LeanExe.X86.Execution.SSE.odd_correct` expresses the shifted operand as twice the quotient by four plus one if the remainder is nonzero.  `LeanExe.X86.Execution.SSE.half_round` compares the original and reduced quotients and their positions relative to the midpoint, including ties.  `LeanExe.X86.Execution.SSE.double_half` uses the rounded value after conversion.  For an exactly representable scaled integer, `LeanExe.X86.Execution.SSE.decode_exact` inverts its packing even when the significand has fewer bits than the format's precision.

For saturation, `LeanExe.X86.Execution.SSE.flags_above` tests the source value in subnormal units.  `LeanExe.X86.Execution.SSE.flags_zero` includes NaN in the zero case of the unsigned conversion.  On the upper half of the finite input range, `LeanExe.X86.Execution.SSE.quantum` gives divisibility by the spacing of adjacent representable magnitudes.  `LeanExe.X86.Execution.SSE.sub_offset` uses this spacing to prove that subtracting 2^63 is exact, including at 2^63.  `LeanExe.X86.Execution.Sim.Operations.fixed` applies to programs that pass the syntax check excluding the two float width changes.  For other programs `LeanExe.X86.Execution.Sim.Casts` requires agreement with Talos on each reachable width change.

For conversions between power-of-two units, `LeanExe.X86.Execution.SSE.scale_ratio` cancels a positive common factor before rounding.  `LeanExe.X86.Execution.SSE.scale_up` reduces the ratio to integer rounding and `LeanExe.X86.Execution.SSE.scale_down` reduces it to dyadic rounding.  Both derive equality by comparing the rounded bits.  Rounding the smaller unit first could change the result at a midpoint.

For a global access the emitter bounds the displacement by `8*i < 2^31`.  `LeanExe.X86.Native.Interval.asDispOfLt` needs exactly that bound, whereas the stack slot proof also bounds the end of the slot.  `LeanExe.X86.Execution.Placed.globalCell` recovers both permissions and the address from a global value and its index.  `LeanExe.X86.Execution.InFrame.storeWordAt` separates the machine store from the update to `LeanExe.X86.Execution.Data`.  `LeanExe.X86.Execution.Data.change` keeps all six instance fields.  For an operation that changes the page count, `LeanExe.X86.Execution.Data.update` takes a new page-count word and preserves the other five fields.

`LeanExe.X86.Execution.Sim.Quiet` quantifies over the host type with a strict implicit binder.  With an ordinary implicit binder Lean can supply a fresh metavariable for the host when combining two computations, losing the universal quantifier in the goal.  `LeanExe.X86.Execution.Sim.Quiet.mono` changes the postcondition and `LeanExe.X86.Execution.Sim.Quiet.after` composes a fixed number of integer instructions with a host-independent continuation.

`LeanExe.X86.Execution.Shape.pages_le` bounds the old page count by 65536.  With the zero-extended i32 delta, `LeanExe.X86.Execution.grow_above` identifies the unsigned branch condition with the Talos failure test, including a delta of 0xffffffff.  On success `LeanExe.X86.Execution.Data.grow` reuses the heap proof for the full reserved capacity.  Its dependence on the Talos memory runs through the bytes, so changing the page count preserves the bytes beyond the old limit.

`LeanExe.X86.Native.SetsKeepingDF` carries the direction flag through stack arithmetic.  In a continuation with a flag variable and a proof of direction flag equality, `k _ rfl` can force equality of the entire flags record.  Leave the equality as a goal until the instruction semantics have fixed the new flags.

Use `LeanExe.X86.Slot.Cells.outside` after a slot store and `LeanExe.X86.Slot.Outside.trans` for a sequence with a common scratch area. The postcondition transports arbitrary disjoint PointsTo assertions, the kernel and trace. The scalar argument proof `LeanExe.X86.Copy.arguments` and the result proof `LeanExe.X86.Copy.result` surround a stack Interval in `LeanExe.X86.Copy.run`. To include entry and return, `LeanExe.X86.Copy.invoke` needs the machine layout, frame contract, two encoding checks and the body interval for the contents after the argument copy. The executing input can be arbitrary, including the initial contents of the scratch area.

For the entire linked call, `LeanExe.X86.Link.MappedCall.layout` obtains the executable slices from a single mapping of the function. Combine a stack expression certificate with `LeanExe.X86.Link.StackArtifact.call` and discharge the copy and extent check by kernel reduction. Compare the result to a separate formula by uniqueness of the Wasm run, as in `LeanExe.X86.Det.linked_call` and `LeanExe.X86.Det.native_determinant`. For the insufficient-budget branch, `LeanExe.X86.Link.MappedCall.reject` requires the guard alone and no store-fault policy. See `LeanExe.X86.Det.rejected`.

At entry with a null vector and no arguments or results, use `LeanExe.X86.Execution.rejected` or `LeanExe.X86.Execution.stack_failure` with the [instance and stack layout](../../../x86/DirectX86/InstanceState.lean).  The guard leaves the view and direction flag unchanged.  The charge comes from the installed image.  `LeanExe.X86.Execution.of_reaches` and `LeanExe.X86.Execution.of_path` embed integer paths into the guest execution relation, preserving MXCSR and all vector registers.

`LeanExe.X86.Execution.Ready.entry` recovers the saved return address from the stack mapping.  `LeanExe.X86.Execution.Body.invoke` combines a body proof with admission and refund.  Record the bytes the body can change with `LeanExe.X86.Execution.Writes.of_outside` and the surviving values with `LeanExe.X86.Execution.Writes.word`.  When the old value can change and only the mapping is needed, `LeanExe.X86.Execution.word.refresh` derives a new value from preservation of the kernel state.  `LeanExe.X86.Execution.Back.after` combines the final store and results with preservation of caller and host memory.

`LeanExe.X86.Execution.Prefix.cut` splits a finite source derivation at the first call that exceeds a smaller budget.  `LeanExe.X86.Execution.Move.over` identifies the activation that adds the charge.  For a stateful call, use `LeanExe.X86.StateModule.trap_steps` and `LeanExe.X86.StateModule.touch_steps` as examples of indexed Talos paths.  In the small-step machine, global IDs resolve aliases.  The fuel interpreter indexes the store directly.  When comparing the two on globals beyond index zero, account for the IDs in the store.

`LeanExe.X86.Execution.Site.stackBytes` excludes the initial return address.  `LeanExe.X86.Execution.Reserved.of_budget` proves `LeanExe.X86.Execution.Reserved` when the entire budget fits.  For a smaller mapping, prove `LeanExe.X86.Execution.Covered` by bounding the charges at every prefix within the budget.  `LeanExe.X86.Execution.Reserved.entry` then bounds the initial charge on admission.  Under a nested call, `LeanExe.X86.Execution.Sim.Callers.stackBytes` accounts for the charges of the suspended frames.  The running sum uses `LeanExe.X86.StaticSum.Stack.stackBytes` and `LeanExe.X86.StaticSum.Launch.of_started` to apply the bound to the stack that the Linux loader maps.

`LeanExe.X86.Execution.allocate` reads the installed charge at function entry and records whether the compiler selected a register expression.  A source call inside that expression consumes no additional native frame.  `LeanExe.X86.Execution.nested` records a zero charge until control returns to a caller with separately compiled calls.  For an upper bound that also counts inlined calls, `LeanExe.X86.Execution.nested_le` suffices.

`LeanExe.X86.Execution.Prefix.safe` and `LeanExe.X86.Execution.Prefix.unique` use Talos step determinism up to a return or trap.  `LeanExe.X86.Execution.Stopped.unique` compares two derivations at the first unaffordable call, including the store and ordered requests.  `LeanExe.X86.Execution.Infinite.agree` compares the configurations and requests at every step.  Apply `LeanExe.X86.Execution.Simulation.of_terminal`, `LeanExe.X86.Execution.Simulation.of_stopped`, or `LeanExe.X86.Execution.Simulation.of_infinite` to the corresponding machine execution.  The stopped case also needs source safety.  For a single charged frame, `LeanExe.X86.Execution.CorrectAt.singleFrame` separates the charge from the remaining source steps.

For an exhaustive outcome use `LeanExe.X86.Execution.Implements.total`.  A single evaluation that runs out of fuel supplies a lower bound on execution length.  `LeanExe.X86.Execution.Start.divergence_iff` needs exhaustion at every fuel value.  `LeanExe.X86.Execution.Fuel.Advances.diverges` uses the one-step tail of each longer derivation to preserve the lower bounds along a single path.  `LeanExe.X86.Execution.Diverges.agree` makes that path and the request sequence independent of the budget.  To compute the exact effect prefix when an infinite computation outgrows a finite stack, apply `LeanExe.X86.Execution.Simulation.infinite` and identify the first excessive charge with `LeanExe.X86.Execution.FirstOver`.

For an imported entry, `LeanExe.X86.Execution.import_return` and `LeanExe.X86.Execution.import_trap` record one request in declaration order.  `LeanExe.X86.Execution.importTarget` uses the entry table to reach the dispatcher.  `LeanExe.X86.Execution.correct_import` needs a resolved, responsive host.  A universal statement about replies alone admits a dispatcher with no replies.  `LeanExe.X86.Execution.compiler_of_defined` reduces compiler correctness to the definitions, including private functions.  For a finite example, `LeanExe.X86.StateModule.Entries.definitions` separates reasoning about calls from the linked offsets used by `LeanExe.X86.StateModule.counter_definitions`.

When the stack expression is recognized, use `LeanExe.X86.Native.Object.compiled_stack_call` for the installed text, or `LeanExe.X86.Link.Artifacts.compiled_call` for linked files with a known image. Prove recognition by reflexivity for a concrete syntax tree. `LeanExe.X86.Slot.recognized` gives the exact instruction stream and `LeanExe.X86.Native.compile_checked_expression` supplies the copy and body checks. The separate rule `LeanExe.X86.Link.Artifacts.compiled_frame` proves the short-budget return even when the function has loops or uses registers. Use the table equality to fix the entry offset before evaluating the frame size and debit, as in `LeanExe.X86.Det.rejected`.

For the selected register path with known compiler image and installation, use `LeanExe.X86.Link.Artifacts.compiled_register`. The register tree reads only parameters even if the original program uses locals or an inlined call. Keep the full local types for validation. `LeanExe.X86.Link.Artifacts.register_code` gives the whole window, and `LeanExe.X86.Link.register_call` needs the ordinary mapped frame plus `peak` temporary cells immediately below it. For a worked example of both budget outcomes see `LeanExe.X86.Madd.linked_call` and `LeanExe.X86.Madd.native_madd`.

For a register expression whose address or stack layout does not fit the original Ends rule, `LeanExe.X86.Register.run` accepts a span in any suitable executable mapping and cells with arbitrary initial contents. `LeanExe.X86.Register.Cursor.tree` preserves slots at and above the current stack depth and counts the optional move in a selection using the sign bit. For a new body writing a result slot, combine `LeanExe.X86.Slot.Outside.widen` for each distinct write region with `LeanExe.X86.Copy.invokeBody`. Preserve R12, R13 and RSP through the body. The transformation `LeanExe.X86.Slot.Interval.body` handles existing stack intervals with zero additional storage.

The postcondition of `LeanExe.X86.Copy.invokeBody` includes a frame rule for caller permissions. Apply `LeanExe.X86.Slot.CallerMemory.call` to carry an arbitrary PointsTo assertion through the budget debit, two saves, scratch writes and result store. Apply `LeanExe.X86.Slot.CallerMemory.refund` after the final write. Disjointness from the saved registers is sufficient, since the return word is only read. For a new operation preserving every register except RAX and RCX, `LeanExe.X86.Slot.Keeps.retains` supplies the remaining nonvolatile register obligations.

For calls from a compiled function, use `LeanExe.X86.Native.Object.compiled_direct` at the E8 offset marked by the decoder. This recovers the preceding setup bytes from the object's text and identifies the target in the entry array. For imported calls use the resulting eight-step rule. When working directly with linked file bytes use `LeanExe.X86.Command.Delivers.calls` and give candidate offsets at the start of the move, eleven bytes before E8. The checker re-encodes the LEA, so an unaligned vector displacement fails even if division by eight recovers a plausible slot number.

For defined calls, apply `LeanExe.X86.Link.setup` before `LeanExe.X86.Link.RunsLinked.invoke` or `LeanExe.X86.Link.RunsRegister.invoke`. The pre-call stack pointer is 24 bytes above the base of the two saves and return word. The push needs no assumption on the old return value. When proving a continuation use `LeanExe.X86.Link.PreparedCall.resume` to compose the memory permissions across the push and refund. `LeanExe.X86.Link.RejectsLinked.invoke` also preserves the pushed return address below the restored stack pointer.

To include the status test after a defined call, use `LeanExe.X86.Native.Audited.window` with a mapping of the compiler's text. The success rules `LeanExe.X86.Link.RunsLinked.through` and `LeanExe.X86.Link.RunsRegister.through` take a prepared layout for the registers after the LEA and return to the byte after JNE. `LeanExe.X86.Link.RejectsLinked.through` returns status 4 at the failure target. Keep the entire 24-byte interval below the scratch, budget and result regions so its last eight bytes are available on return. To derive the low target and fall-through bounds together, use `LeanExe.X86.Native.exitFacts` with the enclosing end and the size of the mapped text.

For a linked ELF without a whole-image compilation equality use `LeanExe.X86.Link.windows`. The table consists of 12-byte records containing three little-endian 32-bit values, the setup offset, target offset and slot number. Each proof checks the record against the final executable, the entry array and its predecessor. For large programs split at any row and combine the parts with `LeanExe.X86.Link.Windows.append`. Requiring non-overlap across the split prevents counting the same interval twice. A list of successful checks does not imply completeness of the list.

For a real out-of-line call with a live operand under its arguments use `LeanExe.X86.Link.RunsLinked.caller` or `LeanExe.X86.Link.RunsRegister.caller`. The input comes from `LeanExe.X86.Slot.Cells.vector` and the full frame is recovered by `LeanExe.X86.Link.Returned.frame`. When the argument slots are computed earlier in the body, `LeanExe.X86.Link.PreparedCall.arguments` transports the layout across those instructions. Use `LeanExe.X86.Link.WordResult.continues` to extend a successful run to any caller stack tail. The fixed-fuel argument is the one from [direct-call-stack-tail](../direct-call-stack-tail/README.md). The example `LeanExe.X86.DetPlus.body_run` keeps a literal live while four argument slots are passed to a different function and then uses the result in an addition.

When kernel reduction of an entire checked compiler result grows too large, use `LeanExe.X86.Native.compile_stages` to separate generation, the decoder walk, final displacements, calls and image checks. All stages share the exact same bytes. For a sparse set of E8 bytes, `LeanExe.X86.Native.directCalls_of_candidates` uses a linear pass over the list to prove that every candidate is covered. Include occurrences in immediates and displacements. The check at a candidate still uses the decoder's boundary map. In the two-function example the map has 596 bits and the only candidate is at offset 496.

Repeated appends in the kernel copy the preceding byte list.  For large images, rewrite with `LeanExe.X86.Native.Packed.build_eq` to compare generation results by byte length, little-endian value, entries, labels, and fixups.  The two text operations use `LeanExe.X86.Native.PackedText.pack_emit` and `LeanExe.X86.Native.PackedText.pack_put32`.  The latter requires four bytes in range.  `LeanExe.X86.Native.Packed.Same` relates the result of a builder action on ordinary and packed states, including failure.  For a new action, unfold its definition, apply the bind and loop rules at reducible transparency, and use the [frame proofs](../../../x86/DirectX86/PackedFrame.lean) for the individual emissions.  Eager unfolding of the state monad consumed the heartbeat budget before exposing those subgoals.  `LeanExe.X86.Native.Packed.generate_same` covers arbitrary control depths.  `LeanExe.X86.Native.Packed.link_same` preserves relocation order and the first error.

To bound peak memory, [the generator](../../../x86/DirectX86/PackedImage.lean) separates the proofs at function boundaries.  `LeanExe.X86.Native.Packed.through_succ` checks the next definition with the previous text, slot count, labels, and pending displacements.  `LeanExe.X86.Native.Packed.build_finish` recovers the whole pass with linking.  `LeanExe.X86.Native.Packed.compile_image` combines these equations with the decoder, targets, calls, and frame checks.  The object equalities `LeanExe.X86.StateModule.exact_object` and `LeanExe.X86.SumFile.exact_object` use that result.

[The decoder generator](../../../x86/DirectX86/ImageCheck.lean) checks each distinct instruction once.  `LeanExe.X86.Native.Row.boundaries_eq` verifies the coverage, order, and boundary map.  On a large file, generalize the disk before unfolding the displacement or call check.  Rewrite with `LeanExe.X86.Link.Disk.at_text`, `LeanExe.X86.Link.Disk.extract_text`, and `LeanExe.X86.Link.Disk.marked_bits`.  Substitute the disk before kernel reduction.  Simplifying a concrete byte array first caused the simplifier to traverse the file at each access.

To close a body that calls another function, keep a `LeanExe.X86.Slot.NestedMemory` fact across the body in addition to the updated locals. `LeanExe.X86.Link.Subframe.active` transports the callee's mapped save slots and scratch area from the initial state across the outer frame entry and incoming copies. Use `LeanExe.X86.Link.Subframe.prepareCall` on the live locals. `LeanExe.X86.Copy.invokeNested` then uses the preserved result vector, exit code and saved caller slots to prove the complete return. When applying the last rule, rewrite the desired result to the final word first and give the body, frame and vector parameters explicitly. In the two-function example this avoids reducing the whole linked window during unification.

An outer call can be admitted when its callee is rejected. Use `LeanExe.X86.Copy.invokeFailure` for the outer refund and return. The proof obligation ends at the error branch target and supplies status, stack pointer, instance pointer, budget field and preserved memory. No normal result store is permitted in this derivation. The wrapper in `LeanExe.X86.DetPlus.decline` takes this path for budgets from 96 through 175 and preserves the whole external vector.

For the ordinary compiler, start with `LeanExe.X86.Native.Object.compiled_contracts`. Only the successful object equality is required up front. Get a single image and descriptor, the exact ELF text and imported dispatch rules. Instantiate the last clause on any mapping of those bytes, then supply the function lookup. `LeanExe.X86.Native.function_contract` derives the frame and rejection rule for every function. Prove `LeanExe.X86.Native.hasCallProof` for a particular function to recover the corresponding all-input rule. The frame and register proofs also work at an arbitrary unchanged mapping through `LeanExe.X86.Link.image_frame` and `LeanExe.X86.Link.image_register`.

For an import-free module, `LeanExe.X86.Native.Object.compilePure_iff` reduces successful restricted compilation to ordinary compilation plus source coverage. Use the existing decode theorem to identify the source module before reducing the coverage check. `LeanExe.X86.Native.Object.compilePure_correct` gives the ordinary object equality and complete call coverage in one step. Out-of-line composition can have a separate proof even if the automatic predicate is false.

When an object equality is available but the file theorem expects a compiler image, use `LeanExe.X86.Link.Artifacts.compile_iff` with the object size bound. `LeanExe.X86.Native.Object.elf_injective` recovers both section contents by comparing lengths at fixed distances from the end. For a common module, `LeanExe.X86.Native.Object.describe_entries` then compares the encoded entries before the signature tags. The record suffix can be variable length because each serialization step extends a byte prefix. `LeanExe.X86.Link.Disk.entries_valid` discharges the word bounds for the table read from disk and gives its strict ordering.

For the link between a particular source function index and the displacement bytes, `LeanExe.X86.Native.compile_entries` uses the label array from the actual generation. `LeanExe.X86.Native.invoke_fixups` identifies both displacement positions without reducing the push fold. `LeanExe.X86.Native.indexed_call` also needs preservation of those links and the final decoded opcode. A direct-call audit alone gives a destination in the table without identifying the source label.

To use a covered callee on either lowering path, start with `LeanExe.X86.Link.Artifacts.all_calls` for the restricted compiler or `LeanExe.X86.Link.Artifacts.calls` and a coverage proof for the ordinary compiler. `LeanExe.X86.Link.execute` supplies the source result independently of the mapping. `LeanExe.X86.Link.WordResult.unique` compares two fuel bounds by evaluating at their sum plus one. For a live caller use `LeanExe.X86.Link.CorrectAt.window` and the same table lookup. Success uses the temporary region selected by the compiler. The ten-instruction error rule follows the status branch and only needs the short budget after the shared setup.

When a changed frame encoding moves a linked expression, recover its position from the checked arithmetic rows, and check that the entire interval lies between the entry and its successor. The record child calculation starts fifty bytes before row 44. The membership and byte checks are distinct from the candidate scan.

For repeated calls with a word accumulator, provide a two-argument source result for arbitrary words to `LeanExe.X86.Link.CorrectAt.stream`. The induction in `LeanExe.X86.Link.Executes.scan` identifies the machine answer by uniqueness. The tail of `LeanExe.X86.Link.Drives` starts with that answer. A fresh call setup is allowed on every step. See `LeanExe.X86.WordSum.running_sum` for an application to exact files. The input and output lists contain words. Decimal conversion and host control flow remain external.

If the next instruction observes a changed local, use `LeanExe.X86.Slot.Segment.flow` to enter `LeanExe.X86.Slot.Flow`. Compose `LeanExe.X86.Slot.Flow.write` and `LeanExe.X86.Slot.Flow.append` at the updated parameters and locals. For a final branch to the innermost label with unchanged stack shape, use `LeanExe.X86.Slot.Flow.back_edge` for the fixup, `LeanExe.X86.Slot.Flow.break_zero` for the source and `LeanExe.X86.Slot.Interval.jump` for the signed displacement. For an unsigned comparison followed by a conditional branch, `LeanExe.X86.Loop.decides` and `LeanExe.X86.Loop.condition` use the same i32 predicate.

For a guarded linear load, separate the fixup in `LeanExe.X86.Bounds.emit_load64` from the comparison in `LeanExe.X86.Bounds.taken`. Only the successful path needs `LeanExe.X86.Bounds.address` and a readable data word. The two outcomes of `LeanExe.X86.Bounds.run` include instruction fetch and the branch target. To carry a readable context, page count and data word across a preceding frame update, supply disjoint intervals to `LeanExe.X86.Bounds.across`. The load can overwrite RDX in addition to RAX and RCX. See `LeanExe.X86.Slot.read_step` and `LeanExe.X86.Slot.ChildLoad.read` for composition with surrounding code and an arbitrary Wasm continuation.

`LeanExe.X86.Memory.unalignedLoad` and `LeanExe.X86.Memory.unalignedStore` apply at any byte address to a span of one to eight bytes below 2⁴⁷.  The store requires distinct virtual addresses to map to distinct physical bytes.  The [translation proof](../../../x86/DirectX86/CrossPage.lean) applies before the [split](../../../x86/DirectX86/PieceOrder.lean).  A successful `LeanExe.X86.Memory.Resolves` computation leaves the instruction state unchanged.  A failed one can request another translation while its page fault is pending.  The `none` case propagates that fault across the interleaving and requires the delayed bit at the exit.

For a split operand, `LeanExe.X86.Memory.Partition` records each piece at its byte offset in address order.  `LeanExe.X86.Memory.Pieces` allows any permutation of the partition.  Apply `LeanExe.X86.Memory.Pieces.read` to the bitwise OR of the shifted fields and `LeanExe.X86.Memory.Pieces.write` to the concatenated writes.  Reads use stability for each requested byte.  Writes use distinct physical addresses to justify the permutation.

For a stack access, `LeanExe.X86.Native.Interval.Seen.memory` returns the stack below the operands and the emitted access at its next slot.  `LeanExe.X86.Execution.InFrame.access` follows the comparison and the unsigned jump, using the bounds epilogue on failure.  On success, `LeanExe.X86.Execution.effective` justifies the change from the natural-number range test to a 32-bit Talos address and a 64-bit pointer.  The strict positivity of the operand width is necessary at 65536 pages.  `LeanExe.X86.Execution.InFrame.readHeap` takes the data as a bit vector of the requested width.  `LeanExe.X86.Execution.InFrame.writeHeap` takes the store effect at every heap representing the initial memory, since loading the source register preserves the representation.

## Following a loop through a linked file

For counter loops, use a decreasing natural difference and retain the machine words in the invariant. Strict unsigned comparison at entry proves the next index cannot wrap. In `LeanExe.X86.Loop.iterations`, give the invariant explicitly when instantiating the theorem. Its stability proof quantifies implicitly over the initial and final registers. A fixed native instruction count is unnecessary. Use `LeanExe.X86.Loop.Path.bind` for intermediate states and `LeanExe.X86.Loop.Path.halts` at a terminating continuation. The exhausted case `LeanExe.X86.Loop.Valid.stop` needs no invariant about the body.

Track scratch words even when the source stack is empty. `LeanExe.X86.Loop.body_scalar` starts with those left by the header and produces those required by the increment. `LeanExe.X86.Loop.unmarked` skips the arm without any precondition on its data. Its variable shift uses `LeanExe.X86.Loop.shifted_eq` and its conditional jump uses `LeanExe.X86.Loop.skip_if`. For the loop's effect on locals and memory see `LeanExe.X86.Loop.scalar_run`. `LeanExe.X86.Loop.scalar_certificate` binds this proof to the bytes, including the branch over the unused arm. The file specialization `LeanExe.X86.SumFile.scalarLoop` requires a clear suffix of mask bits at the loop head.

For a statement with forward and backward fixups, use the same enclosing labels for generation and linking. In `LeanExe.X86.Loop.compiled_loop` the linked suffix supplies the actual extent through the last external target. The checked projection compares only the regenerated interval. `LeanExe.X86.Loop.verify_loop` ties it to a run at that same position. A kernel reduction of the 1,272-byte example exhausted memory with individual byte pushes. `LeanExe.X86.Native.emitChunk_runtime` lets the kernel reason about one append per chunk while retaining the executable fold.

For a mixed loop, separate an initially exhausted range, an unmarked slot and each case of a marked slot. `LeanExe.X86.Loop.empty_run` needs only the null property of marked slots and preserves the store. A guarded write changes the invariant. See `LeanExe.X86.Bounds.store_run` for both outcomes, `LeanExe.X86.Bounds.across_store` for surrounding frame accesses, and `LeanExe.X86.Bounds.ReadWrite.prepend` for a preceding read with the same handler. Prove the offset equation using interval lengths before composing the steps. `LeanExe.X86.Loop.magic_read` and `LeanExe.X86.Loop.count_read` illustrate successful header checks.

Use `LeanExe.X86.Loop.scan_run` to calculate the final state from the initial snapshot. `LeanExe.X86.Loop.Plan.run` reduces the memory premises to initial permissions, values and separation from earlier writes. This needs only those locations accessed on the chosen path. Use `LeanExe.X86.Loop.History.keep` for data outside the write set and `LeanExe.X86.Loop.History.link` for the value at the last write. `LeanExe.X86.Loop.certify_scan` connects the result to the same file position as the compiler proof. See `LeanExe.X86.SumFile.fieldScan` for an application.

For composition across control constructs, use `LeanExe.X86.Native.sequence_balance` when the output type stack equals the initial one. `LeanExe.X86.Native.sequence_split` keeps the original base if operands are still live. `LeanExe.X86.Native.sequence_closed` and `LeanExe.X86.Native.sequence_failure` handle unreachable suffixes. A fresh call on the new type stack changes the base and needs a separate proof.

Use `LeanExe.X86.Native.checked_region` to pair a successful balanced compilation with the linked slice and continuation. `LeanExe.X86.Native.Stage.flow` lifts local and arithmetic sequences. `LeanExe.X86.Native.Stage.append` joins the intermediate builder, source and target predicates. For a structured example see `LeanExe.X86.Loop.CountedCertificate.staged` and `LeanExe.X86.SumFile.recordStage`. In the enclosing source proof, first abstract over the instruction under the block as in `LeanExe.X86.Loop.block_break`. Simplifying the interpreter directly on the concrete loop exceeded the simplifier step limit.

## From an ordinary compilation to all the calls

For the compiler's returned byte array before linking, apply `LeanExe.X86.Native.Object.verified_object_calls`. If you already have an object file as a disk, use `LeanExe.X86.Native.Object.verified_disk_calls` directly, as in `LeanExe.X86.MutableSum.object_call`. The length proof `LeanExe.X86.Native.Object.elf_text_fits` uses the full ELF decomposition so it also works for an empty text section. The round trip `LeanExe.X86.Link.Disk.contents_ofBytes` retains trailing zero bytes via the stored size.

When specializing the existential image to a file, use injectivity of the two successful compiler results, substitute the image, then run `dsimp only` on the bound and call rule. This reduces the image projections before unification can start evaluating the actual ELF bytes. Without this step the mutable sum example reached the default recursion limit.

For a module-wide check, use `LeanExe.X86.Native.Image.verifyCalls_iff` to specialize to any index with a function lookup. It also gives the converse when proving acceptance. This avoids repeating the argument about pairing definitions with their indices.

To prove rejection, first exclude both expression paths. Then one unsupported instruction suffices for `LeanExe.X86.Native.Image.rejects_unsupported`. The induction in `LeanExe.X86.Slot.Linear.analyze_unsupported` generalizes the incoming height, so no evaluation of a long prefix or concrete image is needed. See `LeanExe.X86.DetPlus.wrapper_rejected` for a proof independent of the export list.

For long bodies, keep the structural recursion in the proof. The invariant in `LeanExe.X86.Slot.Linear.collect_eq` composes a reversed prefix with the analysis of the remaining program at the prefix's final height. This covers rejection anywhere in the suffix. As in [compiled folds](../linear-compiled-folds/README.md), register `LeanExe.X86.Slot.Linear.analyze_eq_analyzeTR` before the first compiled caller.

Find the actual builder at function entry with `LeanExe.X86.Native.Object.compiled_origins`. The register path checks the Wasm body but emits different code. On the stack path `LeanExe.X86.Native.Origin.resume` lets a balanced stage continue at exactly the builder reached in the compiler proof. For an example of composing a local write with an enclosing block, see `LeanExe.X86.Loop.composed_scan`.

For a function that overwrites its parameters, the scratch vector also represents the current parameter list. `LeanExe.X86.Slot.Linear.arguments_put` handles a parameter update and `LeanExe.X86.Slot.Linear.values_put` shows when the live operands survive. The binary rule reads the left operand below the right operand. Use `LeanExe.X86.Slot.Linear.analyze_ok` for prefixes or `LeanExe.X86.Slot.Linear.validate_ok` for an entire function. These proofs quantify over the initial vector. When the incoming values in non-parameter slots differ, use `LeanExe.X86.Slot.WordFlow.call` and uniqueness of the source result as in `LeanExe.X86.Link.image_flow`.

For automatic coverage at any installation, use `LeanExe.X86.Native.Object.compileVerified_correct`. Use `LeanExe.X86.Native.Object.compileVerified_iff` in the other direction with ordinary compiler equality and a concrete image. For the ELF on disk, `LeanExe.X86.Link.Artifacts.verified_calls` gives every call from one success equality. See `LeanExe.X86.MutableSum.certified` and `LeanExe.X86.MutableSum.running_sum`. To use a handwritten body proof on the same bytes, see `LeanExe.X86.Link.Artifacts.flow_call` and `LeanExe.X86.MutableSum.installed`.

To recover the production pass as well as the final call, apply `LeanExe.X86.Native.Object.verified_passes`. After ruling out the two expression paths, obtain `LeanExe.X86.Native.LinearPass` as in `LeanExe.X86.MutableSum.compiler_pass`. The actual entry frame can differ from the analysis frame in every label and patch position. `LeanExe.X86.Native.enter_types` and `LeanExe.X86.Slot.Linear.emitted` suffice because the supported operations use only the locals field. For the assignment variant that retains a value and drops it immediately, use `LeanExe.X86.Slot.Linear.tee_drop`.

For partial coverage, `LeanExe.X86.Link.Artifacts.checked_calls` still supplies a call rule for any individually validated function. See `LeanExe.X86.DetPlus.checked_inner`. To migrate an expression-only proof, apply `LeanExe.X86.Native.Object.verified_of_pure` without evaluating the new compiler.

When the client has an application input type and a named Wasm result theorem, apply `LeanExe.X86.Link.Artifacts.verified_export` directly. Instantiate the packing function and answer in the goal first. See `LeanExe.X86.MutableSum.export_rule` for a pair of words and `LeanExe.X86.Det.export_rule` for a whole argument vector. The postcondition for a machine continuation receives the mathematical answer. The proof uses uniqueness of the source result before composing the continuation.

## Control flow and call depth

[Structured.lower_ok](../../../x86/DirectX86/SymbolicRun.lean) is the
source theorem for a selected symbolic tree. To extend a translator
operation, prove the execution equation at an arbitrary frame, then
use the continuation in `LeanExe.X86.Runtime.Structured.Sound` to transport the chosen value.
Preserve the caller's stack below the arguments and supply the callee
with fresh locals. Symbolic loop restarts consume translation depth.

For a native loop use [the control rules](../../../x86/DirectX86/ControlRun.lean).
`LeanExe.X86.Native.Control.Follows.append` passes fallthrough to the suffix and propagates
other outcomes. `LeanExe.X86.Native.Control.loop` requires the body postcondition at a
zero-depth break to reestablish the invariant at the header. Check the
actual jump first. `LeanExe.X86.Native.Control.relative` expresses both displacement signs
as subtraction of machine words. For a carried value, `LeanExe.X86.Native.Control.transfer`
includes the optional slot copy. For calls, `LeanExe.X86.Native.Control.window_call` reuses
the installed function contract. In `LeanExe.X86.Native.Control.recurse` the body may invoke
a recursively proved contract only at a smaller depth.

Use `LeanExe.X86.Native.Control.Condition.run` at a guard. A zero test
uses one operand and 25 bytes. The binary path uses two words and 33
bytes. `LeanExe.X86.Loop.compareBy` uses
`LeanExe.X86.Native.Control.Relation.correct` to account for the sign
and overflow flags together. At a join use
`LeanExe.X86.Native.Control.Route.join` with the result type list of
the conditional. `LeanExe.X86.Native.Control.routeOutput` checks each
leaf against the single result word and combines dependencies from
both arms. This includes calls inside a nested result expression.

For stack-balanced word computations, nested conditionals and loops,
`LeanExe.X86.Native.Control.Region.check_ok` supplies the body simulation. The executable
checker `LeanExe.X86.Link.Dynamic.validate` takes the image and entry offsets. Its
[installation theorem](../../../x86/DirectX86/ControlObject.lean)
requires the source decomposition, exact compiler output and linked
sections. Use a successful source invocation to get a machine path,
then `LeanExe.X86.Loop.Path.bind` to continue after return. This avoids guessing a common
instruction count for different arguments.

For an automated decomposition use
`LeanExe.X86.Native.Object.compileChecked_correct`. A successful compilation
provides the same object as the ordinary driver, with an execution rule
for every definition. The driver includes every success of the total
driver by `LeanExe.X86.Native.Object.checked_of_verified`. The two branches
of `LeanExe.X86.Native.Control.choice_ok` may have different step counts.
On a linked executable use `LeanExe.X86.Link.Artifacts.checked_executions`
and a successful source result. For an unselected stack function,
`LeanExe.X86.Link.Execution.stack` constructs the empty temporary mapping.
See [multiply-add](../../../x86/DirectX86/MulLoopFile.lean) for the full
application. Keep the source termination proof separate from the
simulation so the number of native iterations can depend on the input.

For a single out-of-line call between linear spans, use
`LeanExe.X86.Native.Control.plan` and `LeanExe.X86.Link.Artifacts.out_of_line`.
The resulting `LeanExe.X86.Link.OutOfLine` derives the child result from
its total call rule. The proof of `LeanExe.X86.Native.Control.Splice.run`
keeps the live operand suffix below the arguments. Supply an additional
mapped child frame and the sum of the two frame charges.

For a native CALL, `LeanExe.X86.Link.Execution.window` consumes the source
result rule, installed execution, placement and target entry. Use
`LeanExe.X86.Copy.invokeNestedPath` when the caller body may change the
budget field and write below its own stack frame. The memory bound then
uses the lowest reserved address of the nested calls.

When kernel evaluation of a large decoder walk exhausts memory, use
[ScanPart](../../../x86/DirectX86/ScanParts.lean). Check instruction
starts against the same byte array in small batches. Append the
resulting equalities and apply `LeanExe.X86.Native.ScanPart.boundaries` to construct the
whole mark array. The position lists can be generated by an untrusted
tool because the kernel checks every transition.

For larger sections, `LeanExe.X86.Native.checkSlices_ok` consumes the byte
list from the front. Each slice must be exactly one complete instruction.
[DoubleDetObject](../../../x86/DirectX86/DoubleDetObject.lean) uses the
result to certify its complete scan.

For successive calls, the mapped stack remains available while the
old scratch values may be destroyed. Use `LeanExe.X86.Slot.Cells.reuse`
with the unchanged address space and a proof that the code is intact.
It reconstructs both permissions from the *current* memory contents.
`LeanExe.X86.Link.Subframe.reuse` applies this to the save area and
local slots of a previously reserved callee. Supply the low address
of the deepest reservation when composing calls of different sizes.
`LeanExe.X86.Native.Control.Series.eval` keeps one live operand vector
for the source and target at each call. It combines the previous
continuation with the remaining source fuel and transports the frame
invariant through the returned status branch.

To compose callers that are themselves called, close the reservation
relation over the stack pointer, remaining budget and target index.
The relation contains only placement and budget facts. Code validity
and the source and machine rules come from
`LeanExe.X86.Native.Control.graph_ok`. Its induction uses the previous
round of targets, so there is no hypothesis that execution of a caller
implies execution of itself. Apply
`LeanExe.X86.Native.Control.Backed.refresh` across changes of frame to
refresh the arbitrary scratch values for *all* reachable callees.

When calls appear under a branch or loop, use
`LeanExe.X86.Native.Control.Motion.append` to join balanced sequences
and `LeanExe.X86.Native.Control.Motion.branch` or
`LeanExe.X86.Native.Control.Motion.iterate` for the selected path.
Reserve space for both alternatives up front. The invariant must track
the low address across repeated writes in the callees.
`LeanExe.X86.Native.Control.Motion.finish` uses the supplied terminating
invocation to identify the result at the return site. Apply
`LeanExe.X86.Link.movingCalls` to include the installed frame and return.

For a callee containing a dynamic loop, do not assume termination on
other arguments. `LeanExe.X86.Native.Control.Safe.iterate` and
`LeanExe.X86.Native.Control.Safe.returns` recover the exact stack of a
non-exhausted invocation. Use
`LeanExe.X86.Native.Control.Series.partialRun` to resume the caller at
its original fuel. `LeanExe.X86.Native.Control.rounds_ok` proves source
stack shape and the native return rule together. The stack reservation
must include calls under both arms, even at child entries. Use
`LeanExe.X86.Link.linkedFrame` for the entry, mapped slice, rejected
budget, argument checks and exit of each function.

For a recursive graph, an unbounded reservation would require an
infinite supply of lower stack frames. Index both the source and target
obligations by the remaining depth. Use
`LeanExe.X86.Native.Control.Depth.descend` at CALL and keep the same
bound at a local branch. In `LeanExe.X86.Native.Control.readyAtDepth`
a zero-depth caller has no callee premise. At successor depth the
induction hypothesis supplies both source and native behavior for any
member of the graph. `LeanExe.X86.Native.Control.recursiveCalls` applies
this argument to a single entry. Prove termination separately for a
concrete recursive program.

For a two-word instruction, use `LeanExe.X86.Slot.emitPair` to get
the compiler bytes. `LeanExe.X86.Slot.computePair` proves the memory
update using a register rule. `LeanExe.X86.Slot.Interval.of_computes`
places it inside arbitrary surrounding code. For a variable shift
use `LeanExe.X86.Slot.ShiftKind.shift` for the register effect and
`LeanExe.X86.Slot.ShiftKind.correct` for the value. These rules
account for both outcomes of the processor choice for SAR overflow.
`LeanExe.X86.Slot.Segment.shift` includes code generation and the
source transition. `LeanExe.X86.Slot.Linear.shift` specializes the
segment to an arbitrary stack height for the program analyzer.

For an explicit return, use `LeanExe.X86.Native.Control.Safe.exit`
and `LeanExe.X86.Native.Control.Motion.exit` after the expression
producing the result. Prefix a balanced region with
`LeanExe.X86.Native.Control.Delivers.append`. A jump to the function
label under two result conditionals needs depth two.
`LeanExe.X86.Native.Control.Reply.leave_one` consumes one level.
`LeanExe.X86.Native.Control.Settles.branch` and
`LeanExe.X86.Native.Control.Delivers.branch` account for the fact
that a return bypasses the local join. Use
`LeanExe.X86.Native.Control.Settles.returns` and
`LeanExe.X86.Native.Control.Delivers.finish` for the caller. In
`LeanExe.X86.Link.Usable.window` distinguish the source arity from
the number of words available at the call site. Even when a call
consumes no words, its result occupies the first slot above the live stack.

Use the uniformity proof in the checked route to transport an interpreter execution from separate parameter and local lists to one list of frame words. [The packing proof](../../../x86/DirectX86/ControlFlat.lean) handles writes on both sides of the split. Its [loop rule](../../../x86/DirectX86/ControlFlatScope.lean) includes fuel exhaustion. This property concerns interpreter states. Entry code must still establish the initial word values.

For a routed function with extra i64 locals, use the parameter count for the argument vector and the sum of parameter and local counts for the first operand and result. [The zeroing rule](../../../x86/DirectX86/ControlInitialize.lean) establishes initial values from arbitrary scratch contents. [The packed invocation rule](../../../x86/DirectX86/ControlPacked.lean) preserves the caller's operand suffix. Use the packed delivery theorem with a path starting after the zeroing stores. A jump to the result copy still uses the end of the whole body, which includes those stores.

When closing a result block, check forward jumps with the end of the block prepended to the list of target addresses. For the two arms of a conditional, prepend the same join address to both lists. The [result-block rules](../../../x86/DirectX86/ControlScope.lean) discharge a local break as fallthrough and decrement an escaping branch. The [empty-block rule](../../../x86/DirectX86/ControlGuardPath.lean) checks the jump over the remainder even when that remainder makes calls.

At an explicit result transfer, first infer the height after the final expression. [The result move](../../../x86/DirectX86/ControlCarry.lean) checks both displacements and preserves all parameter and local slots. Model the discarded operands as an arbitrary list below the top word in the source continuation. The destination takes just the top value.

For a loop that tests at the bottom, join the balanced update and the final operand computation before applying the [back edge proof](../../../x86/DirectX86/ControlRepeatPath.lean). Restart at the beginning of the update. The untaken edge skips the unconditional jump.

For a proof with an arbitrary continuation after a compiled call, first apply the [uniform linked-file rule](../../../x86/DirectX86/ControlSimulation.lean). The [storage requirement](../../../x86/DirectX86/ControlStorage.lean) depends on the selected strategy. For recursion, supply the reservation at the source fuel used to prove the result. The continuation receives the same ABI guarantee on every path. When a specialized totality or exact step count matters, retain the underlying strategy-specific theorem as well.

To compose a sequence of calls whose input shape or running time depends on each row, supply an argument vector, a fuel bound and the pure step on the accumulator to [Implements.stream](../../../x86/DirectX86/ControlStream.lean). The induction generalizes the initial accumulator. Each continuation gets the ABI postcondition and a rule that accepts a fresh mapping for the next row. Use `totals_prefix` to state the returned word as a fold over any nonempty prefix. Check the linked bytes separately for each driver even when both use the same object.

When code follows a value-producing block or conditional, [Delivers.resume](../../../x86/DirectX86/ControlResume.lean) takes a series starting at height one. The earlier result is already in the first operand slot. Require a matching normal exit before supplying the series. Propagate the PC of an outward transfer unchanged, even if the skipped suffix contains calls.

A temporary i32 between two word-stack boundaries can use a [Chunk](../../../x86/DirectX86/ControlChunk.lean). Prove the source rewrite with an arbitrary suffix, frame packing, and a path from the entry PC to the exact end of the operation. [The extension rule](../../../x86/DirectX86/ControlWiden.lean) still checks both memory displacements when the upper bits are already zero. For a test of the stack path use a four-argument caller so that a successful register lowering cannot remove the intended CALL.

For a scalar signature with mixed types, use [Typed.Fits](../../../x86/DirectX86/TypedStack.lean) for the operand stack and `LeanExe.X86.Native.Typed.params` for the incoming vector. Only operand slots require zero upper halves for narrow values. [Span.get](../../../x86/DirectX86/TypedRead.lean) proves the intervening 32-bit register write when the source is a narrow parameter. Compose the spans at a common stack shape and PC with [Span.append](../../../x86/DirectX86/TypedSpan.lean). [Checked.call](../../../x86/DirectX86/TypedCall.lean) identifies the result for arbitrary scratch words by uniqueness of the source result. Its source conclusion retains every older value below the arguments.

## Calls with mixed scalar types

Use `LeanExe.X86.Link.Artifacts.checked_implements` to obtain a rule for each definition and reduce `LeanExe.X86.Link.convention` and the storage requirement at the selected entry. For a typed scalar call, [the continuation rule](../../../x86/DirectX86/ControlSimulation.lean) `LeanExe.X86.Link.Implements.then_scalar` consumes a source execution on the reversed decoded parameter list. Its continuation gets the bits of the actual source value. High bits of narrow arguments are unrestricted.

For an i32 pair, derive the zero upper halves from `LeanExe.X86.Native.Typed.Encodes.clean` at the point of use. [TypedCompare](../../../x86/DirectX86/TypedCompare.lean) uses these equalities to justify the compiler's 64-bit comparisons. [TypedNarrow](../../../x86/DirectX86/TypedNarrow.lean) uses the 32-bit write to get a zero upper half even after addition overflows. [Signed byte extension](../../../x86/DirectX86/TypedSign.lean) first extends the sign to 32 bits and then zeros the high half of the result word.

Keep the number of arguments separate from the index of the returned word. [Initialization](../../../x86/DirectX86/TypedInit.lean) starts after the copied arguments and ends at the first instruction of the body. The result slot follows the last local. [The return rule](../../../x86/DirectX86/ControlFrame.lean) `LeanExe.X86.Copy.invokeAt` uses both indices.

[Typed control](../../../x86/DirectX86/TypedScope.lean) records how much of the stack survives a fragment and how much source fuel its nested scopes require. Composition takes the minimum preserved height and the maximum nesting depth. At a block boundary use `LeanExe.X86.Native.Typed.Span.exit` to identify the original prefix beneath the results, then check both destinations and both output stacks for an `if`.

For one exported scalar function at text offset zero, [the linked scalar rule](../../../x86/DirectX86/TypedArtifact.lean) packages both object equalities, the budget rejection path and the successful execution. Apply `LeanExe.X86.Link.Artifacts.scalarExport` with a source equation for arbitrary input words. See [the unsigned maximum plus a base](../../../x86/DirectX86/MaxPlusFile.lean) for a function with a local and a branch.

[Typed chunks](../../../x86/DirectX86/TypedChunk.lean) translate between the typed stack and `LeanExe.X86.Slot.Linear.values` on either side of a straight-line sequence. A word caller can make a call after such a sequence if all live operands have returned to i64. Use [the argument decomposition](../../../x86/DirectX86/TypedArgs.lean) to relate a mixed argument vector to its reversed source stack. The machine rule [Delivers.window](../../../x86/DirectX86/ControlCallee.lean) takes a returned word and the callee's execution proof.

[Reinterpretation](../../../x86/DirectX86/TypedBits.lean) uses the same stored word for both types. [Absolute value](../../../x86/DirectX86/TypedAbs.lean) uses the AND mask for f32 and bit reset for f64. Neither proof needs a floating-point rounding hypothesis.

For successive calls with different argument widths, [recover the type stack](../../../x86/DirectX86/TypedCompose.lean) at each call, then use [the dependency rounds](../../../x86/DirectX86/TypedGraph.lean) to discharge the callee proofs. [Composed.nested](../../../x86/DirectX86/TypedNested.lean) includes the zero stores, frame and return. The continuation rule `LeanExe.X86.Link.Implements.then_typed` takes the reservation for the whole call chain and returns the scalar bits in slot zero.

When a call is nested in an arm, [Chain.branch](../../../x86/DirectX86/TypedBranch.lean) collects both arms' call obligations. [The recovery check](../../../x86/DirectX86/TypedCompose.lean) proves that every required target appears in the reservation. [The enclosing rule](../../../x86/DirectX86/TypedEnclose.lean) keeps the operands below the label. [Implements.streamAs](../../../x86/DirectX86/ControlStream.lean) uses the resulting ABI for an arbitrary list of parsed rows, as in [the resettable sum](../../../x86/DirectX86/ResetSumFile.lean).

For a branch that leaves several scopes, [passageAt](../../../x86/DirectX86/TypedPass.lean) tracks the result types and operands below each label.  [Landing.finish](../../../x86/DirectX86/TypedExit.lean) closes the function after fallthrough, a transfer to the function label, or an early return.  For a restart use [Passage.loopRun](../../../x86/DirectX86/TypedBack.lean).  Apply [Typed.loops_ok](../../../x86/DirectX86/TypedLoop.lean) to the checked image, its placement, and the source execution as in [Outward.returned](../../../x86/DirectX86/Outward.lean).  The earlier [post-test](../../../x86/DirectX86/TypedRepeat.lean) and [pre-test](../../../x86/DirectX86/TypedWhile.lean) examples use [Fragment.condition](../../../x86/DirectX86/TypedAgain.lean) for the narrow condition and older operands.

For a typed cycle, first [check closure](../../../x86/DirectX86/TypedCycle.lean) under the nested call sites of every retained body. [The depth contract](../../../x86/DirectX86/TypedDepth.lean) gives access to a child at smaller depth. Keep arbitrary operands below the arguments in [the source equation](../../../x86/DirectX86/TypedComplete.lean) until the result has returned. Use [the linked implementation](../../../x86/DirectX86/ControlImplements.lean) at the fuel of the supplied execution.

For a 64-bit global access, [the global word rules](../../../x86/DirectX86/GlobalWord.lean) use a readable pointer at R12 + 24, a `Cells` region for the globals, and an `At` fact for the frame.  `LeanExe.X86.Global.getWord` updates one frame slot.  `LeanExe.X86.Global.setWord` takes separation of the target word from the frame and returns `Outside` for that word alone.  Carry a separate proof of disjointness for any other region to preserve across the write.  [Bounds.storeAt_run](../../../x86/DirectX86/StoreOps.lean) handles an aligned store through any base register with a displacement.

Both global access rules preserve the direction flag.  `LeanExe.X86.Copy.takeArg`, `LeanExe.X86.Slot.fillDF`, and `LeanExe.X86.Slot.pairDF` carry that equality through stack operations.  `LeanExe.X86.Slot.undefineDF` covers both choices Rattle gives the CPU for undefined arithmetic flags.  In particular, `imul` can change sign, zero, parity, and auxiliary carry while preserving the direction flag.  `LeanExe.X86.Copy.saveFirst` writes the first result and `LeanExe.X86.Copy.exitToRefund` reaches the epilogue on a normal or trap exit.

`LeanExe.X86.Execution.Placed.table` recovers the pointer read at R12 + 24.  `LeanExe.X86.Execution.Placed.tableCell` and `LeanExe.X86.Execution.Placed.argumentCell` recover the first words of the two arrays after entry and scratch writes.  `LeanExe.X86.Execution.Scratch.thenDo` composes instructions that preserve all memory outside the current frame.  After an update to the first i64 global, `LeanExe.X86.Execution.Back.replaceFirst` rebuilds the store relation using the surviving memory and the refunded budget.  `LeanExe.X86.Execution.setTrap_call` and `LeanExe.X86.Execution.touch_call` use these rules for a write before a trap and an addition with a returned result.

`LeanExe.X86.Link.Artifacts.linkedImage_of_compile` identifies the code read from the executable and the descriptor bytes.  Use `LeanExe.X86.Link.Disk.text_word` and `LeanExe.X86.Link.Disk.text_body` before kernel reduction at known offsets.  Collect the local equalities over arbitrary code and entry tables, as in `LeanExe.X86.StateModule.Entries.of_offsets`.  Combining those goals on the concrete disk caused one check to exceed 10 GiB.  The resulting `LeanExe.X86.StateModule.Entries.repeatCall` works across a null-vector trap and a single-slot call on the same instance.  `LeanExe.X86.StateModule.observe77` applies it to the linked bytes.

## Initializing an instance from the descriptor

`LeanExe.X86.Native.Object.Info.read_compiled` derives a complete parse of the version 2 records from successful ordinary compilation, module validity, and the size of the object.  The proof uses the Wasm decoder's fixed-width and counted reads.  For a new field, prove that the reader leaves an arbitrary suffix untouched.  `LeanExe.X86.Native.Object.Info.rows` inverts a loop that prepends each record and reverses the accumulated parts at the end.  `LeanExe.X86.Native.Object.Info.padding_eq` moves a word-aligned prefix outside the padding operation.

`LeanExe.X86.Native.Object.Info.Describes.initial_memory` identifies the source-ordered copies, including overlaps, with the bytes of the Talos initial store.  `LeanExe.X86.Native.Object.Info.copy_segments` proves the copies in Rattle.  For unrelated words, preserve their whole region with `LeanExe.X86.Execution.Writes.region` and then select the word with `LeanExe.X86.Execution.mapped.words`.

For a first call on a fresh allocation, `LeanExe.X86.Native.Object.Info.linked_fixed` and `LeanExe.X86.Native.Object.Info.linked_of_casts` recover the descriptor from the linked file.  `LeanExe.X86.Native.Object.Info.Program.invoke` supplies the index, entry, signature, and simulation.  The caller provides `LeanExe.X86.Native.Object.Info.Caller` before initialization.  The lookup key is the complete UTF-8 byte sequence.  The C interface that takes a terminated string measures it with `strlen`.

## From a fixed-address ELF to the guest ABI

`LeanExe.X86.Link.Disk.fixed_bytes` recovers the mapped bytes of a load segment from a successful file check.  `LeanExe.X86.Link.Loaded.words` projects one initialized machine word.  For a zero-filled range, prove the byte invariant at an arbitrary index and split at the addresses of writes.  `LeanExe.X86.Execution.Writes.put` preserves every disjoint range.  The [integer sum](../../../x86/DirectX86/StaticReady.lean) uses this proof for the whole reserved memory, including the part above the initial page count.

`LeanExe.X86.Link.Disk.accepted` checks the fixed entry and each load segment against Rattle's ELF parser.  `LeanExe.X86.Link.Disk.mapped_segment` and `LeanExe.X86.Link.Disk.clear_segment` recover the segment for a file interval or a zero-filled range.  `LeanExe.X86.Link.Disk.loaded` then derives the byte permissions and values from Rattle's process image.  Use `LeanExe.X86.Link.Disk.started` for any allowed load and `LeanExe.X86.Link.Disk.boot` for the executable loader.  `LeanExe.X86.Link.Started.ordinary` gives initial registers for the instruction cycle.  Linux's stack limit bounds growth.  The smaller `stackBytes` bounds the space that the loader guarantees below the initial RSP.

`LeanExe.X86.Loop.CodeAt.step` and `LeanExe.X86.Loop.CodeAt.branch` check the encoding at the current offset and continue from the resulting registers.  The length selects the representation of a branch displacement.  For accesses within one aligned eight-byte word, `LeanExe.X86.Memory.whole` handles translation, retries, and the proof that Rattle reads or writes the full operand.  `LeanExe.X86.Runtime.viaRegister` and the relative call rule share `LeanExe.X86.Runtime.callToLow`.  See the [startup proof](../../../x86/DirectX86/StaticBoot.lean) for the indirect call and the [exit proof](../../../x86/DirectX86/StaticExit.lean) for the status branches.

`LeanExe.X86.Execution.Heap.read32` and `LeanExe.X86.Execution.Heap.write32` relate four mapped bytes to Talos's little-endian memory operations.  `LeanExe.X86.StaticSum.lowBytes` extracts the lower four bytes of an eight-byte argument.  `LeanExe.X86.StaticSum.choose` selects an instruction address from a proposition equivalent to the condition on Rattle's flags.  Proving that equivalence separately keeps the branch proof independent of the arithmetic instruction that set the flags.

The [retry proof](../../../x86/DirectX86/Attempts.lean) uses induction on a finite number of interruptions.  `LeanExe.X86.StaticSum.Calling.issue` recovers the buffer and syscall registers on each attempt.  `LeanExe.X86.StaticSum.retry` follows the comparison and the backward branch after an interrupted syscall.  `LeanExe.X86.StaticSum.written` projects only the accepted bytes of the final write to standard output.  `LeanExe.X86.StaticSum.Process.of_runs` replaces each abstract guest callback by execution under the same OS model.

`LeanExe.X86.Execution.Instruction.cycle` combines the byte proof and the dispatch proof in `LeanExe.X86.Execution.UserCycle`.  Rattle fetches the bytes and clears RF before dispatch.  `LeanExe.X86.StaticSum.Issue.cycle` and `LeanExe.X86.StaticSum.Exits.cycle` give the syscall arguments in the kernel registers after the same instruction cycle.  `LeanExe.X86.StaticSum.Process.cycles` converts a dispatcher proof into `LeanExe.X86.StaticSum.Executes`, retaining the operation and its buffer pointer across all retries.

Rattle compares the privileged fields at retirement with the last saved registers.  For a repeated instruction these can differ from the entry registers after a partial commit.  `LeanExe.X86.Execution.After` gives `PrivilegedUnchanged` relative to that save.  `LeanExe.X86.StaticSum.ToKernel` preserves the vector state and reconstructs the return address and the unaffected registers in `syscallContext`.  The Linux buffer check also needs `taskSize`, which excludes the final page below 2⁴⁷.

For one thread with inherited descriptors, `LeanExe.X86.StaticSum.Kernel.initial` recovers `LeanExe.X86.StaticSum.Kernel.Ready` and Rattle's `Alone` from the executable Linux loader.  `LeanExe.X86.StaticSum.Kernel.normal` handles the stack, vDSO, and file mappings.  For syscall 60 use `LeanExe.X86.StaticSum.Kernel.exit_wp`.  The last thread releases its locks before the process ends.  The rule for syscall 231 takes a different path.

`LeanExe.X86.StaticSum.Kernel.Ready.send` reduces a read on descriptor zero to the kernel's checks on the output buffer and signal records.  `LeanExe.X86.StaticSum.Kernel.Ready.checked` proves that the inherited descriptor allows removal of the temporary record when the reply arrives.  Use `LeanExe.X86.StaticSum.Kernel.read_exchange` with `LeanExe.X86.StaticSum.Kernel.scatter_wp` to retain the unmodified buffer suffix.  `LeanExe.X86.StaticSum.Kernel.read_wp` and `LeanExe.X86.StaticSum.Kernel.write_wp` pass the result and the resulting memory to the continuation.

For a deterministic reply chosen from earlier events, `LeanExe.X86.StaticSum.Kernel.log_eq` identifies the state of `LeanExe.X86.StaticSum.Kernel.streams` with the trace.  The request is already its last event.  `LeanExe.X86.StaticSum.Kernel.exchange` removes that event to recover the log on which the host chose the reply.  The buffer length, count, and descriptor checks appear in `LeanExe.X86.StaticSum.Kernel.read_answer` and `LeanExe.X86.StaticSum.Kernel.write_answer`.

`LeanExe.X86.StaticSum.Kernel.Place` combines a predicate on possible retry states with a Boolean requiring RF.  In `LeanExe.X86.StaticSum.Kernel.Starts.compute` a delayed fault may keep the place, while an uncounted retirement must move to the place requiring RF.  Rattle's return from an interrupt preserves a set RF.  The next retirement must advance past that place.  The inductive `LeanExe.X86.StaticSum.Kernel.Plan` gives both the invariant and the decreasing relation for Rattle's `Spec`.

For a syscall, `LeanExe.X86.StaticSum.Kernel.Starts.kernel` discharges fetch, faults, and entry to the kernel.  `LeanExe.X86.StaticSum.Kernel.Starts.transfer` applies the continuation to the returned registers and the changed memory.  To prove termination under the scheduler, apply `LeanExe.X86.StaticSum.Kernel.Starts.of_execution` with `LeanExe.X86.StaticSum.Kernel.Uncut`, then `LeanExe.X86.StaticSum.Kernel.Starts.total` with a valid footprint and a single ready thread.  The proof uses `LeanExe.X86.StaticSum.Kernel.refines` and Rattle's adequacy theorem.  `LeanExe.X86.StaticSum.Kernel.reaches_exit` uses the existence of a fair run to give a reachable final state.

Use `LeanExe.X86.Execution.Instruction.single` when the saved registers stay unchanged.  For a repeated instruction, `LeanExe.X86.Execution.Resumes` relates the saved state to either the retry invariant or the continuation after progress.  The exception case in `LeanExe.X86.Execution.MappedFault` also requires a delayed fault and a mapping for the faulting access.  A batch can write words that RCX still counts as pending.  In `LeanExe.X86.Memory.String.iter_step`, keep the completed prefix and quantify over the rest of the destination.  `LeanExe.X86.Execution.Stalled` requires RF to change from zero to one with all other registers unchanged.  `LeanExe.X86.Memory.String.instruction` uses the incoming RF to exclude a second such suspension.  Induction on RCX in `LeanExe.X86.Memory.String.chain` then covers every refetch after progress.

`LeanExe.X86.StaticSum.System.resolved` relates calls in the interpreter to the three WASI imports.  `LeanExe.X86.StaticSum.System.responsive` constructs a reply state for any valid call site.  For execution, `LeanExe.X86.StaticSum.System.callback` uses the fixed instance address and the saved return word to reach that reply through machine instructions.  `LeanExe.X86.StaticSum.runGuest` applies the rule to a whole sequence of calls.  A relation between the two logs at return must survive the exit code.  `LeanExe.X86.StaticSum.finish` preserves the machine view, so `LeanExe.X86.StaticSum.toExit` can use the final trace at the syscall.

For a stream proof, `LeanExe.X86.StaticSum.Reliable.stream` represents the unread suffix by dropping the number of bytes returned so far.  It allows a write of zero bytes when the rank decreases.  `LeanExe.X86.StaticSum.Schedule.reliable` constructs a family of schedules with positive progress on each nonempty write.  The [composition](../../../x86/DirectX86/StaticRun.lean) keeps the guest simulation and the peak stack bound as separate premises.

## Stack bounds for direct calls

`LeanExe.X86.Execution.Depth.of_checks` takes two Boolean checks.  One compares each entry charge with the immediate in its code.  The other checks the peak of each callee against the caller's peak less its own charge.  The scan descends into blocks, loops, and both arms.  `LeanExe.X86.Execution.Depth.preserve` carries that bound through Talos steps, including branches to stored continuations and returns to saved callers.  `LeanExe.X86.Execution.Depth.Bound.within` requires a single instance with resolved imports that never throw Wasm exceptions.  `LeanExe.X86.Execution.Within.take` then changes a finite derivation's budget without changing its calls or store.

## Byte ranges across linking

For an ordinary compilation, `LeanExe.X86.Native.Interval.definition` recovers the builder states at a function's entry and the next entry, or the text end.  `LeanExe.X86.Native.Interval.Stays.function_t` preserves earlier bytes, labels, and fixups across either emitter.  For a sequence inside one function, `LeanExe.X86.Native.Interval.Seen.split` carries the final labels and frame capacity into both parts.  Apply `LeanExe.X86.Native.Interval.Seen.raw` to read ordinary bytes and `LeanExe.X86.Native.Interval.Seen.rel` to recover the signed jump target.  The proof uses `LeanExe.X86.Native.Interval.link_keep` for bytes outside displacement fields.

The common frame proof uses the final 21 bytes to relate the maximum slot count to the reservation at entry.  Both `LeanExe.X86.Native.Interval.Definition.stack` and `LeanExe.X86.Native.Interval.Definition.register` give `LeanExe.X86.Native.Interval.Edges.slots`.

When an instruction changes the operand stack, restarting the compiler on the tail would change the height below which operands are protected.  Apply `LeanExe.X86.Native.Interval.Seen.pending` once at block entry.  `LeanExe.X86.Native.Interval.Pending.plain` returns the remaining pass with the same height.  `LeanExe.X86.Native.Interval.Pending.br_if` gives the jump and fallthrough passes.  `LeanExe.X86.Native.Interval.Pending.loop` marks the header before the body.  `LeanExe.X86.Native.Interval.Pending.iff` gives separate builder intervals for both arms and a single label for their continuation.

For a symbolic immediate or displacement, `LeanExe.X86.Native.Bytes.fields` splits a Rattle form into header, operand bytes, and immediate.  `LeanExe.X86.Native.Bytes.immediate` and `LeanExe.X86.Native.Bytes.memory` let the kernel check the fixed fields separately from the variable bytes.  This avoids normalizing the encoder on an open term for every branch condition.  `LeanExe.X86.Native.Interval.Relative.code` converts the linker's signed displacement equality to a portable encoding for the installed PC.

For branches carrying several values, `LeanExe.X86.Native.Interval.Seen.shifts` composes word moves in increasing address order.  The destination starts at or below the source.  The first write therefore leaves the source of every later move intact, even when the two ranges overlap.  `LeanExe.X86.Native.Interval.Pending.go` and `LeanExe.X86.Native.Interval.Pending.conditional` give positive instruction counts and preserve the direction flag.

For nested control, `LeanExe.X86.Native.Interval.Remainder.plain` keeps the join at the end of the current arm.  `LeanExe.X86.Native.Interval.Scopes.keep` requires equality only below the current operand base.  `LeanExe.X86.Native.Interval.Scopes.land` recovers the Talos target and its remaining code from the protected operands and the emitted result moves.  `LeanExe.X86.Native.Interval.Running.conditional` accounts for a positive number of machine steps on either outcome.  `LeanExe.X86.Native.Interval.Running.enterLoop` and `LeanExe.X86.Native.Interval.Running.leave` can take zero machine steps.  For these steps count the current program and the pending continuations, with one extra unit for each open scope.  Counting the current program alone fails on exit.

`LeanExe.X86.Execution.Segment.reaches` turns an integer instruction count into a step of a ranked simulation.  A step of length zero must preserve the machine, have no requests, and decrease the rank.  `LeanExe.X86.Execution.StepRule.progress` collects the silent steps up to a fetch on one fixed infinite trace.  `LeanExe.X86.Execution.Simulation.of_steps` takes the same relation for normal completion, rejection of a call that would exceed the budget, and divergence.  Its two exhaustion premises distinguish the initial entry from a nested call.

## From interpreter fuel to Talos steps

`LeanExe.X86.Execution.Fuel.ValidOps.code` composes a checked instruction with the remaining program at the same fuel.  Control bodies and callees use the preceding fuel.  `LeanExe.X86.Execution.Fuel.Checks.call` keeps the caller's operands below the arguments.  In `LeanExe.X86.Execution.Fuel.Checks.loop`, a branch to the header already enters the next iteration.  `LeanExe.X86.Execution.Fuel.Eval.restart` removes the extra entry step by determinism.  The first entry and the branch account for the two steps in the lower bound.

`LeanExe.X86.Execution.Fuel.ValidOps.result` gives a terminal path or a path at least as long as the fuel.  `LeanExe.X86.Execution.Fuel.toPrefix` recovers a finite stack bound from the first case.  To prove safety at a state after `k` steps, `LeanExe.X86.Execution.Fuel.Settled.safe` uses fuel `k+1` and determinism in the second case.

`LeanExe.X86.Execution.Fuel.source` proves safety and the correspondence for any defined function of a valid module.  `LeanExe.X86.Execution.Fuel.canonical` uses distinct global identifiers up to the module's global count.  It permits a shorter list of identifiers, since Talos leaves an index unchanged when it has no identifier.  `LeanExe.X86.Execution.Fuel.Env.good.memory` requires preservation only above the previous page limit, where growth will expose zeroes.

For a floating-point instruction shared by both interpreters, `LeanExe.X86.Execution.Fuel.unaryFloat` and `LeanExe.X86.Execution.Fuel.binaryFloat` separate the scalar function from its injection into a typed operand stack.  Keeping that function as a parameter avoids reducing its arithmetic when matching the stack type.  Direct reduction of a symbolic binary64 absolute value used several GiB during elaboration.
