# Checking an optimized Wasm file against a verified input

An external optimizer supplies a file.  The recipient has a proof of `Verified.Memory.Artifact` for the input, the source specifications, and public lemmas for checking the changes.  The recipient can establish the result without evaluating the optimizer.  The [four examples](../../../tests/translation) start with the O3 file of a registered module.

## Changes to function bodies

Prove `LeanExe.Optimization.Context.Same` for the original and proposed programs at every fuel value.  In the [reduction example](../../../tests/translation/Reductions.lean), `Translation.loops` applies a public loop rule and compares the resulting instruction encoding with the proposed one.  Equal successful results of `Wasm.Encoding.programInto` with an empty suffix identify the same program.  Use `Wasm.Encoding.programInto_eq` to obtain the encoding judgments and `Wasm.Encoding.Decoder.instrs_seq` to identify their decoded programs.  Two failures give no such equality.

For an edit inside a loop, `Translation.keep` preserves a common instruction and `Translation.nested` lifts the argument through a loop in a block with an unchanged continuation.  In the [combined example](../../../tests/translation/Combined.lean), `Translation.scaled` proves the shift and addition at a direct multiplication.  The [inlined call](../../../tests/translation/Inline.lean) uses `Translation.called` with the original callee’s parameters, locals, body, results, and type index.  The block around the shift count preserves exhaustion at low fuel.  The second read of the operand relies on the intervening instructions preserving the local.

`Translation.replace` applies the proved edit to every matching body.  A second function with the same body would also change.  `LeanExe.Optimization.Context.chain` composes the changes against the same input module.  For two edits to one body, the second proof starts at the result of the first.

## Checks on the file

`Translation.file` uses `Verified.Memory.formsOfEncoding` to recover the form of each body from the encoding judgment.  `LeanExe.Optimization.Context.correct` lifts the edits to all calls in the module, and `LeanExe.Optimization.Equivalent.trans` composes that result with the input proof.  The file proof checks the complete output including exports, locals, and unchanged bodies.  Reflecting bodies from a file supplies terms for the proof.  The encoding equation and the [literal comparison](../../../tests/TestSupport/ArtifactAudit.lean) bind the proof to the delivered bytes.

`ArtifactAudit.checkFile` compares the file theorem with the requested source, target, bytes, and format.  `ArtifactAudit.entries` compares each transferred statement with the original, including the binders.  For a separate specification, `ArtifactAudit.checkInstance` compares the whole statement with an instance of the transfer theorem.  The [reductions proof](../../../tests/translation/Reductions.lean) applies `Verified.Memory.Artifact.master` to the three mathematical specifications and `Reuse.sessionFor` to the same file.  The [session theorem](../../../tests/TestSupport/WordSession.lean) uses the final store and retained ownership from one call to satisfy the next call’s premises.
