# Private optimization VKBs for Wasm

A private verification knowledge base (VKB) for Wasm optimizations records when to try a rewrite, which theorem justifies it, and how it performed on each target.  The producer can keep the search procedure, rejected candidates, and measurements private.  A recipient can compare the proposed file with LeanExe’s O3 output to see the edit.  The public proof can also reveal the identity or invariant behind it.

## Checking and running a file

The producer supplies a Wasm file and identifies the LeanExe revision, [registered module](../../tests/verified/modules.txt), export, and [supported rule](translation.md#checking-one-export).  The recipient uses that revision of the public checkout, with the [build tools](../../README.md#commands) on the search path.  The commands run from the LeanExe root.  The example uses a [published proposal](../../tests/translation/Inline.wasm).  For a received file, `WASM` names a separate local copy.

```sh
make build
make translation-file MODULE=fold EXPORT=calls RULE=scale-add WASM=tests/translation/Inline.wasm
```

`fold` is the third field of the registry row for [the Lean program](../../Verified/Examples/Fold.lean).  The [checked build](../verified-manual.md#builds) supplies the source proofs.  The driver regenerates the O3 file, reads the body of `calls` from each file, and constructs the proof from public code.  For this example it reports 23 named transfers for the module and prints a fresh directory under `build/translation/`.

| File | Contents |
|---|---|
| `base.wasm` | The O3 input regenerated from the registered source. |
| `output.wasm` | The checked copy of the proposal, ready for execution. |
| `Proof.lean` | The generated proof of the body change, file theorem, Wasm typing, and specification transfers. |
| `checked.json` | The source, module, export, rule, SHA-256 digests of the three files, and times for proof checking, replay, and the two audits. |

The producer records the revision from `git rev-parse HEAD` separately from `checked.json`.  The two Wasm digests identify any disagreement about the input or output.  The recipient can repeat the check from the supplied bytes without running code from the producer.

The check proves the file properties without executing the proposal.  This separate [Wasmtime call](../verified-manual.md#the-wasmtime-host) on the published file prints `33`, the sum of `5x + 1` for 1, 2, and 3.

```sh
build/tools/leanexe-wasmtime-host call tests/translation/Inline.wasm calls i64 array-u64:1,2,3
```

## Developing an entry

In the [VKB format](../../VKB/TEMPLATE.md), `README.md` describes the pattern, its conditions, a worked case, and failures.  `entry.json` indexes the imports, declarations, examples, and goal shapes.  The producer implements the search outside LeanExe.  The built-in profiles work independently of the private VKB.

For the `fold.calls` example, the producer starts with the O3 file and canonical local declarations.  The second command replays the file proof and audits its dependencies and statements.

```sh
make file-opt-fold OPT=3 GROUP_LOCALS=0
make opt-replay-fold OPT=3 GROUP_LOCALS=0
```

In `build/optimized/O3/fold.wasm`, `calls` reads an array element from local 4 and calls function 8, the helper that computes `5x + 1`.  The proposal replaces `call 8` inside the loop.  The indices belong to this file.

```diff
 local.get 4
-call 8
+block (result i64)
+  i64.const 2
+end
+i64.shl
+local.get 4
+i64.add
+i64.const 1
+i64.add
```

The reusable pattern is a local read followed by a call to a helper that computes `a × x + b` on 64-bit words.  The rule checks the callee’s definition and type.  For `a = 2ᵏ + 1` with `0 ≤ k < 64`, the shift and second read of the local give `(x << k) + x` modulo 2⁶⁴.  The block around the shift count preserves the behavior of the call when execution runs out of fuel.  [The arithmetic proof](../../tests/TestSupport/Scale.lean) establishes the replacement, and [`Translation.Step.call`](../../tests/TestSupport/TranslationFile.lean) composes it with a proof for the remaining instructions.

A Lean producer can return a [`Context.Rewrite m`](../../LeanExe/Optimization/Context.lean).  For each body `p` it supplies a replacement `q` and a proof of `Context.Same m p q`.  `Context.result` applies the rewrite across the module.  The producer encodes the result with `Wasm.Encoding.encode`, writes a separate file, and runs the recipient’s check with `WASM` set to that path.

The [scope check](../../tests/translation/Inspect.lean) requires the exact encoding of the O3 module with one changed body.  The function must have one export and a body distinct from all other defined functions.  [`Translation.replace`](../../tests/TestSupport/Translation.lean) replaces every matching body, so a second match would change a second function.  A different encoding of the locals also fails the check.

The other rule, `loop-length`, checks a specific computation.  [`Translation.loops`](../../tests/TestSupport/Translation.lean) compares the proposed body with the result of the public loop rewrite followed by interval folding.  A producer can choose which export to change, as in the [XOR example](translation.md#examples) that leaves the product loop intact.

## Extending the search or the proof

| Proposed change | Work required |
|---|---|
| Choose another export, workload, or target for an existing rule | The choice can stay private.  The public check accepts `loop-length` or `scale-add` against O3.  One rule can justify several edits within one body. |
| Combine rules or change several functions | Each step needs a proof from its input to its output.  [Combined](../../tests/translation/Combined.lean) changes `calls` and applies two rules in sequence to `words`.  `make translation-check` checks that composition.  The single-export command rejects this file. |
| Introduce a rewrite beyond the public rules | Recipients need a public body proof.  Extending `make translation-file` requires reviewed changes to the [proof generator](../../tests/translation/file.py) and [statement audit](../../tests/translation/Audit.lean), with tests that reject incorrect edits. |

The [public VKB entry](../../VKB/entries/wasm-file-pairs/README.md) explains the proof obligations.  `Context.Same` covers all states and fuel values under [the step relation](../../LeanExe/Optimization/Simulation.lean), which permits different diagnostic messages when both executions report `Invalid`.  `Translation.Single` fixes the scope of a single replacement.  `Translation.file` composes module equivalence with the O3 proof and proves that encoding produces the supplied bytes and decoding recovers the module.  [Replay and the audits](translation.md#what-the-recipient-verifies) check the proof, its axioms, the file literals, and the named specifications with their original premises and postconditions.  The axiom walk permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Deciding where to use an edit

The file theorem gives no execution-time bound.  The [performance plan](../performance.md#one-iteration) compares call time against O3 and the runtime profile, measures variation on identical files, and records memory use and allocation counts separately.  For the published `calls` edit on 131,072 words, [call time relative to runtime](translation.md#execution-results) fell by 9% on two Ryzen machines and rose by 34% on the X925 and 13% on the A725.

`make translation-bench` checks and times the four fold examples.  [`make translation-trials`](trials.md) covers a recurrence, a nested loop, and the Drone planner.  Both targets use fixed inputs and [batch proofs](batches.md) for the warm-up and timed calls.  For a new workload the proof must cover its argument placement, ownership conditions, and heap bound.
