# Memory pass journal

## Moving a scalar entry

The first lookup rule preserved the whole module and changed a caller-visible body. To remove the runtime entirely I tried a narrower interface, one exported scalar result. Searching for `EntryUniform` and `ImplementsPureA` found the transfer pattern in [ScalarTransport](../ScalarTransport.lean). The fixed-module assumption matters. Even an ordinary call can satisfy both store uniformity and the exclusion of tail calls. The portable instruction check therefore excludes every call, including ones in untaken branches. The loop proof follows [ScalarControl](../ScalarControl.lean) with induction on fuel.

## Rewriting a live allocation

The first experiment selected a separately compiled replacement by comparing the original file with the complete Literals example. That approach tied the tool to an example. The production path now reads Wasm instructions and literal data from its argument. The separately compiled calculation survives only as a proof witness for one output. The intended check compares both concrete function shapes and the actual output bytes, so changes to slot assignment or encoding can fail a regression even when both implementations still compute the same result.

The hand-assembled test uses one checked scratch slot and a counter for each of allocation and release. The drop-in replacement for the read reduces to shifting and masking a word. The oracle tests cover the high bit of the eighth byte. The changed release, hidden memory, changed arithmetic, excluded branch bodies and truncated input serve as negative controls.

## Initial environment

`make mem-standalone` passed under Node 24. The first compiler step of `make mem-closed` failed with `lake: command not found`. The same missing executable blocked `make mem-arm`. The standalone fixtures could not test the slot assumptions in `original_shape` and `packed_shape`. That required installing the project toolchain and running the file and native checks in [the pass notes](README.md).

The backend review found different memory requirements. The Arm generators already follow the reachable call graph. For those generators the allocating loop is a better test of the rewrite than a pre-existing leaf. A useful next generalization would calculate and prove a renaming for an acyclic graph of scalar helpers before tackling edits inside ownership-bearing callers.

## Checking the arithmetic in isolation

With the pinned Lean 4.36.0 toolchain installed, I built the dialect modules and tested the two loop definitions and their equality before the larger compiler build reached them. The first proof failed because omega saw the bound on the natural-number residue but could not split the UInt64 equalities. Rewriting the goal with the injectivity of conversion to Nat and reducing the numerals let omega finish. The isolated equality then checked with propext and Quot.sound. The complete module and its file tests must still pass independently.

## Reproducing the focused checks

I fetched each dependency at its manifest revision and installed the repository's wasm-tools 1.251.0. The instruction matcher compiled in the checked build. The focused axiom walk for Verified.Memory.Match reached 6,632 constants from 1,133 repository declarations and found only permitted axioms. The new `make mem-verify` target applies the same check to all the modules used by the examples before testing the generated files.

## Separating checks at the Wasm boundary

A focused compile of the instruction matcher and packing code exposed an extra equality in requireFunction. In the successful match branch, the expected type already contains the actual function. Lifting the equality returned by matchFunction through some suffices. After a combined diagnostic timed out I isolated this definition with the real instruction matcher, and the corrected version compiled.

The first build of the pinned Talos SmallStep dependency exited with code 137 under memory pressure. I retried the dependency alone with one worker and sequential elaboration. These scheduling options leave kernel checking enabled.

The sequential Talos build completed in about fourteen minutes. The original scheduling configuration is back in place for the remaining modules.

## Packing arbitrary short literals

The packed-bytes entry pointed to a comparison of individual bits. For an arbitrary literal, the needed direction starts at the list of bytes and reasons about the word built by a fold. Induction on that list leaves a small shift and a disjoint low byte. The position bound keeps the bit within the word even in the eighth byte. I checked the resulting read and loop equations with the pinned dialect in isolation, then used the loop equation in the artifact proof in place of the split on three residues. This generalizes the arithmetic without assuming that the machine instructions implement it for every possible literal.

## Checking the lookup pass

The checked build accepted LiteralGet. The continuation in Plan.wp_body then failed to parse because the stack value started on the next line at a lower indentation than the field name. Moving the field onto the continuation line let Lean parse the update. The separate checked Lake build of Verified.Memory.Optimize completed, including the static-slice witness and lookupPass. The downstream entry and file tests still need the complete target.

The next focused run built the portability and extraction proofs. The first check of Correct exposed a missing hypothesis for the upper address bound when showing preservation of the caller's region. Pack also needed a public definition of the hint reader because the executable pass exposes its body. Supplying both address bounds and exposing the reader fixed these failures. The Lake build of Correct and Pack then completed together, including the generic packed-byte and loop equations.

The focused axiom walk for LeanExe.Optimization.Pass, Verified.Memory.Pack and Verified.Memory.Correct checked 13,583 repository declarations and reached 38,481 constants. It found only propext, Classical.choice and Quot.sound. The three new VKB entries passed the checker together. The arithmetic entry now imports just the byte dialect and links to the independent static memory entry.

## Checking every supported length

I used the typed expression constructors to send all eight lengths through the Wasm generator while the source reflection proofs were still building. The first run produced all the files but expanded a shell variable in make before running wasm-tools. Naming the eight inputs in the recipe fixed the check. The rerun of mem-lengths and mem-standalone passed. The sixteen compiler-generated files validated and the eight transformed files agreed byte for byte with the independent oracle. Each source and output ran at 257 counts, including the case of a set high bit in the last byte. The three-byte test dropped from 1,604 bytes to 160 and removed 32,896 allocation and release pairs across those counts. These are tests of actual Wasm generation and rewriting. The source reflection and file theorems are separate checks.

## Checking the compiler examples

The focused checked Lake build completed for the memory modules, the compiler examples and the backend dependencies. The build checked the proof witness against both instruction shapes. The transitive audit of this target started at 37,496 repository declarations and reached 72,705 constants, finding only the three permitted axioms. The focused check of the three new verification knowledge base entries, make runner-check, layout and doc-links passed.

The lookup test exercised both the selected function and its existing caller in the emitted Literals module. The 530 calls used 530 allocation and release pairs in the original and zero in the rewritten module. Its memory buffer and contents stayed unchanged. The file size changed from 5,615 to 5,489 bytes. This path retains all the exports and the runtime.

I sent the packed result from the original Literals module directly to the Arm generators. The M7 path generated 315 instructions with no memory area. AArch64 generated 155 with the private area at handoff. These are smoke tests of generation. I also compiled the three-byte output from the typed test, linked it on x86-64 Linux and ran it at count 4096. It returned 436865.

## Verifying the emitted files

The complete mem-verify target passed. The emitted files for the Drone square-root entry, GCD, Fibonacci and the packed loop checked against their all-input specifications. The original Literals input also decoded to the compiler's module. All file theorem axiom reports used only propext, Classical.choice and Quot.sound. The independent execution tests agreed with the source and arithmetic oracles. No diagnostics were emitted for the new Lean modules or tests.

The real Literals module was 5,615 bytes. Packing it in place gave 5,498 bytes with all the exports intact, then extraction gave 160 bytes. The in-memory and file transformations agreed byte for byte. Over the ten original-module test counts, the allocation and release counters went from 69,792 each to zero. The separate scalar witness started at 1,475 bytes, so the test log labels it separately from the allocating input.

I reused the freshly verified mem-closed files for the mem-x86 recipe. The Linux x86-64 object compiled, linked and returned 436865 at count 4096. Its Wasm input matched the typed three-byte test output byte for byte. Neither this execution nor Arm generation establishes a native image theorem.

## Crossing the line writer call

RandomChoice.render passes a word array into putLine and finally truncates every word to a byte. RandomHistogram.render grows an array with appendLine before making the same copy. Both return a buffer that the caller must eventually free. I chose to remove the intermediate array, retain the returned buffer and keep the public word-array helpers usable.

The VKB entries on in-place byte writes and array folds suggested two separate checks. A moved argument must reach its last use for the compiler to update it in place. The value proof can use a map over a list fold with an arbitrary starting state. The low-byte map commutes with set even outside the array, where both updates leave the input alone. Splitting an unfolded dependent byte update initially failed because the size projection hid the array bound. Splitting on the mapped array's bound and rewriting through that projection resolved it.

The checked Lake builds of Narrow and DirectLines completed. The latter contains the witnesses for the proposed Wasm changes, with the original helper at the end and a private byte writer at index eight. The proofs of the two render specifications and the checks of the actual Wasm files are separate obligations.

The first proof of the line equations tried rewriting through local definitions before exposing the loop bodies. Simplifying those lets first allowed the loop map and the array fold map to match. For the final copy, the histogram's build_words theorem reduces the question to the array and list maps of the same low-byte function. Comparing their lists closed the last equality. The size invariant needs no bound on the sum of line lengths because the old and new word-sized totals wrap identically.

A list of ten counts with zero padding relates the histogram's two counted loops to the choice renderer. It is a proof device and is never constructed by the Wasm. The checked LinesProof build proved both call specifications with only the output allocation in the generated bounds. The validator tests passed including mismatched memory, a bad start declaration and an explicit rewrite failure. The separate Narrow axiom walk reached 2,246 constants with only the permitted axioms.

The first histogram file experiment on the checked module matched the separately compiled target byte for byte. The standalone invocation and the in-memory pass agreed. Lean verified the decoded input and output against the common renderer, and the allocator counters across 70 render calls fell from 678 to 70. The validator rejects a no-op inserted into a transitive callee even if the renderer is unchanged. The check of canonical input belongs at the generic file boundary, where it also protects other passes against silent loss of custom sections.

I initially hid the original space allowance under an existential. That proved common results but made it awkward to compare the budgets at the file boundary. Making the old bound a parameter lets the pass promise a strict improvement for every input. For the histogram the bridge was the size of the zero-padded ten-line text. The same list of counts used in the value proof relates the sizing loop to the original word vector. The checked per-input saving is at least 72 bytes, and the new uniform allowance is 264 bytes. These allowances bound growth of the heap top, independently of reuse from the free list.

Comparing the emitted bodies revealed a further opportunity. Choice already exports a byte writer for putPicks. The first candidate introduced a second copy. Sharing the old writer requires checking the additional caller and the movement of two exported functions.

The initial two-demo checked build completed with the Choice bound exactly 8 times the text length plus 56 bytes above the result charge. I reused putLineBytes by exchanging the slots of the two public writers in Choice and redirecting the nested call from putPicks. The original putPicks proof and the new one both use the same equation on represented arguments. The new certificate carries that specification and the zero bound on each side. A short destination can truncate the stored text, so the execution test checks both the bytes actually written and the full length returned.

The source layout check caught four application imports in the verification library. The generic narrowing lemmas, Wasm templates and contracts stay under Verified/Memory. The demo witnesses, equations and certificates now live under Verified/Examples/Lines. This keeps the reusable code independent of the applications it validates. I added the example roots to the full axiom walk as well as the focused one. The first link check also caught an unreachable entry on narrowing. The proof notes now link to it.

For the file checks I wanted evidence about the code in addition to the space bounds. A direct-call traversal descends into both arms of an if, increases the depth at loops and preserves it at blocks. The encoder domain limits compound instructions to these three. The exact output theorems check every reachable caller down to the digit helpers and the single allocation site at depth zero, with the other calls of putPicks checked separately.

The combined audit and a second proof build put the machine under memory pressure. I stopped the obsolete run after the move and separated the example and backend walks, keeping their full transitive imports. For the Lean scripts, switching to module imports alone made the interpreter report missing IR for Histogram.pass. Adding meta imports for the two executable passes fixed it. The checked mem-lines run verified the files, the two sets of call sites, the per-input savings, the writer bounds and the putPicks certificate with only the permitted axioms.

The measured Choice result was 140 allocations before and 69 after across 71 calls, with two empty outputs. The shared writer shrank the module from 4,184 to 4,079 bytes. The histogram still measured 678 versus 70, with an increase from 3,925 to 4,306 bytes. The size increase there reflects the new writer and sizing pass, while the original public word helper remains callable.

The focused audit of the two Lines examples and their transitive imports reached 76,367 constants from 45,892 repository declarations. It found only propext, Classical.choice and Quot.sound. Inspecting the printed Wasm independently confirmed that the new rendering path bypasses both grow sites of the old histogram writer, and that both Choice callers now reach the same byte writer.

The complete make mem-verify run passed after the move and import changes. The separate walk for the other passes, examples and backends reached 72,728 constants from 37,504 declarations with the same three permitted axioms. The walks overlap, so their counts cannot be added. The in-memory and file routes produced identical Wasm for both renderers. The existing literal, closed-entry and packed-loop tests also passed, including generation of M7 and AArch64 code for the packed loop. The two new rendering certificates stop at the Wasm boundary. The layout, link and runner checks and the focused VKB check of the new entry passed.

## Local instruction rewrites

I looked at the bodies in the two renderers and in the scalar examples. The same three-instruction guard occurs inside counted loops, and set followed by get of the same slot appears throughout the cores. I chose a local simulation that compares the entire continuation. An invalid local index has a different diagnostic for local.tee and local.set. The relation allows precisely a change of text between two Invalid results. A real trap still has to carry exactly the same trap message and store.

The VKB note on moving a Wasm entry identified the need to handle loop restarts at smaller fuel. The first loop proof failed to match the interpreter's lemma because its trailing type lists default to empty. Supplying both lists explicitly gave a proof for arbitrary block signatures. The checked simulation module passed its focused axiom walk.

The whole-module proof separates two changes. First the same original instruction runs against a module with rewritten callees. The encoder's ProgramForm restricts the instruction set to the forms the induction handles. Direct calls use the smaller-fuel hypothesis. Then the local rule changes the entry body in that new module. Keeping those obligations separate means a local rule never has to analyze a call graph. The form checker inspects the original code once, and the recursion also handles a loop's restart. A focused axiom walk of the traversal and module theorem passed after the checked build.

The run proof initially split on an expression using toLocals after simplification had expanded that expression to a frame literal. Splitting on the literal exposed all result cases. Tail dispatch requires the runTail hypothesis even though the emitted instruction set does not generate a return call. The induction also handles that case directly rather than requiring more syntactic exclusions.

A right-to-left walk gives each rule an already simplified continuation. Dropping a final constant-false conditional branch exposed a zero-fuel distinction between an empty body and a nonempty one. Keeping a nop there restores equality for every fuel. The checked proofs for constants, conditional branches, zero tests, adjacent writes and reads, and power-of-two multiplication passed the focused axiom walk. I then ran the file optimizer on both rewritten renderers, the whole Drone module and four extracted functions. All seven outputs passed wasm-tools validation.

The transfer proof uses equality of the module fields other than functions to transport Ready and Within. It lifts Runs first, then the pure and heap entry contracts. Its transitive audit reached 44,624 constants. The first check of the two renderers accepted the byte equalities but tried to infer equality of the whole modules from an annotated projection of the exports. Projecting first and simplifying the type afterwards avoids that incorrect inference.

The two optimized render files now have checked export and CallSpec theorems. For Drone, the existing theorem uses ImplementsA directly. Transporting its precondition separately through equality of Within preserved the 2,251,064 byte allowance on the optimized module. The file theorem for compute passed and the expanded transfer audit reached 44,626 constants with the three permitted axioms. Running the whole planner in V8 gave the reference answers on all 116 terrains and the 1,975 other cases. Original and optimized modules had identical allocator counts after each call and identical final memory. The original renderer and scalar tests still passed after moving their shared helpers.

For the four memory-free entries the output layout follows from the same frame and metadata facts. A shared lemma applies the original relocation proof and then the optimizer's pure entry transfer. All four file checks passed. Small definitional-equality tests constrain which rewrites fire, including wrapping overflow, division by zero left alone, a high-bit shift, a depth cutoff and a false guard at the end. The semantic proof alone would also accept an optimizer which did nothing. The instruction counts on the three larger examples and these tests detect that regression.

Direct.transfer and Choice.Shared.transfer let the allocation pass compose with peepholes in memory. The second transfer preserves the zero allowance of putPicks, which also shares the writer. The combined audit reached 76,633 constants with the permitted axioms. The composed pass produced the same bytes as the two standalone CLI calls for both renderers, starting from either a module or the original file.

A comparison of the downstream generators showed that the right sequence depends on the target. The M7 generator used 315 instructions on the packed loop, 300 with the first four rewrites, and 306 with shifts enabled. The AArch64 counts were 155, 148 and 148. Multiplication takes fewer generator instructions on M7 than the general shift sequence. The full Drone planner needs a larger memory area than the current M7 one-page configuration. AArch64 generated 4,482 instructions for the planner entry and 4,372 after simplification. These are lengths of generated instruction lists. They say nothing about speed or machine-level correctness.

The stronger end-to-end file proofs now relate the original render files to the final optimized bytes through the full Direct and Shared contracts. The whole Drone file check covers the exact input as well. The first integrated run completed and the updated endpoint proofs passed.

The backend experiment motivated a selector over a list of equivalence-preserving passes. Each candidate competes against a measured original and runs on that same original. Missing measurements exclude alternatives. The minimum proof needs only natural number order, using explicit Nat lemmas in the small compiler environment. The first attempt relied on order notation from a larger environment and tried to expose a definition depending on private helpers. Moving the helpers under Select and using Nat.le_trans fixed both. The checked selector proves a comparison with every measurable successful alternative as well as the original. Its tests include ties, rejected inputs, missing costs and a regression. The expanded focused audit reached 76,693 constants from 46,204 repository declarations, with only the permitted axioms.

The final make opt-verify run passed, including the 9,129-job checked build, transitive audit, composition and generator comparisons, all seven file proofs, validation and V8 cases. The CLI also refused a valid file with an added custom section and left a pre-existing destination untouched. The guide's encoded-byte example elaborated. The layout, documentation link and runner checks passed. The focused VKB check for wasm-local-rewrites passed. The repository-wide make vkb stopped at a missing LeanExe.A64.Proof.ProgramRuns object. The broader import graph needs many unbuilt proof modules and the remaining 111 MB was insufficient for that build, so this was a focused check of the new entry only.

The extra selector is useful where measured generator costs differ. The simple file pass stays independent of any backend. Neither the fixed rules nor cost selection measures runtime, and correctness of the selected Wasm entry still needs the downstream translation and image obligations before claiming a machine theorem.

## Bounds, loop motion and direct calls

The optimized Drone and histogram binaries still compare fixed counts against the allocation limit. The first rule checks a strict unsigned inequality in Lean, keeps the local write and removes the comparison and unreachable path. An equality at the limit must retain the trap. The local rewrite entry in the VKB helped with the proof for arbitrary continuations and invalid slots. The small compiler environment needs UInt64.not_le for the comparison. Splitting the two slot ranges explicitly avoided a split on the interpreter result. The checked build and focused audit passed.

The two parser loops copy their input length before initializing the accumulator. A conservative frame checker follows fallthrough and branch exits, including effects of a call on the caller's locals. Under.atLoop then carries the equality to every restart. Expanding execOne for symbolic fuel made simplification exceed its step budget. Restricting the unfolding to the two enclosing blocks let the induction handle the restart. In the selected arm, a block preserves the original depth, stack projection and fuel of the conditional. The memory operation and its trap are untouched. The checked builds and audits passed. Printing the files confirmed the loss of one dynamic comparison in each parser, two constant guards in Drone and one in Histogram.

The digit helper has an invariant divisor assignment after a loop exit test. Moving it before the entire loop would write a local even for a zero-trip loop. A guarded preheader repeats just the exit test, at the original depth. The proof separates the first iteration from the restarts. Once the slot holds the divisor, assigning that value again is an identity and Stable.Code proves the remaining body preserves it. This also handles malformed frames and fuel exhaustion before the first assignment. The checked motion theorem and focused audit passed.

Exposing the assignment also lets the pass remove the divisor's zero test when the divisor is known nonzero. I extended the slot checker to blocks by using the identical frame behavior of an if with equal arms. Both digit loops now materialize 10 once in a guarded preheader. The final body still reads that divisor. Across all sites the bounds and motion passes reduced the Choice, Histogram and Drone files to 3,945, 4,127 and 5,516 bytes. All three passed wasm-tools validation. The audit of the motion pipeline passed after rebuilding its dependencies.

Specializing a call requires facts about the original callee. I factored the entry and recursion argument into Change.correct, which accepts a simulation across two modules for each function. Existing local rules still use it by changing the callees first. Context rules apply their local proof in the original module and then transport the new instructions, checking the form of every output body. The checked build covered both proof orders and the focused walk reached 10,270 constants with the permitted axioms.

The normalized speed and altitude helpers match two families of arithmetic functions. The first call-site proof consumed the arguments and fetched the same locals a second time. This kept invalid-slot behavior but grew the planner by 73 bytes. Keeping the arguments on the operand stack and producing only the divisor in nested result blocks preserves the callee's fuel depth. This reduced the growth to 52 bytes for five removed calls. Early unfolding of Locals.get lost the hypotheses for the caller's argument reads. Simplifying the reads before the callee's frame operations solved that issue. The compact variant, call-specialized variant and stage selector all built and passed the focused audit. All four new CLI modes emitted valid Wasm for each of the three demos. Selecting for encoded size kept the loop stage on Drone.
