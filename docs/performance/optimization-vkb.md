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

## Combining entries

For several edits the producer supplies a nonempty list of pairs in application order and the final Wasm file.  A recipient can [check this example](translation.md#checking-an-ordered-list-of-edits) from the public checkout.

```sh
make translation-chain MODULE=fold WASM=tests/translation/Combined.wasm \
  STEPS='[["calls","scale-add"],["words","loop-length"],["words","scale-add"]]'
```

The [public checker](../../tests/TestSupport/TranslationChain.lean) uses the module produced by each step as the next step's input.  `loop-length` determines its output body from that input.  `scale-add` needs the final body of the named export, so it must be the last rule for that export.  The proposal need not include intermediate files or Lean source.  The proof discloses the selected edits, including their order.  Other candidates, the search procedure, and the measurements used for selection can stay in the private repository.

The producer can measure a verified composition against O3, the individual files, and a repeat of the baseline on the target CPU.  Freezing the choice before measuring a second input separates selection from the test of that choice.  A producer distributing a different file for another target needs a separate proof for its bytes.

### Results for two workloads

At [the tested revision](https://github.com/exaspec/leanexe/tree/06eb92b484afbe96a47640e72f8271fe0873553e), the public checker accepted 35 privately proposed files for two modules.  The 1,205 named specification transfers count a specification once per file.  All 13,160 registered cases matched O3, including 15 traps.  The runs included 8,205 allocation checks.  Summed over files, Lean took 1,686 seconds to check the proofs, 1,183 to replay them, 245 to audit axioms, and 97 to check statements.

On a Ryzen 3 PRO 7330U at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8), the public checker in a separate checkout reconstructed all 35 proofs from the supplied Wasm files and ordered edits.  The O3 files and generated Lean sources matched the AArch64 originals byte for byte.  All 1,205 transfers and 70 batch proofs passed kernel replay and the axiom and statement checks.  Wasmtime reproduced all 13,160 outcomes and 8,205 allocation checks.

For each workload and CPU the producer chose one file on a smaller input before testing on a larger one.  Each test used two blocks of balanced rounds and a duplicate O3 file.  The table reports the smaller saving of the two blocks.  Within a block each measured export contributes its median paired percentage saving in call time with equal weight.  Setup and compilation lie outside the call timer.

| CPU | First workload, two exports | Second workload, one export |
| --- | ---: | ---: |
| Cortex-A725 | 28.99% | 0.73% |
| Cortex-X925 | 50.60% | 0.79% |
| Ryzen | 59.68% | 1.50% |

The largest absolute median difference between duplicate O3 runs was 0.38% on the first workload and 0.04% on the second.  One export on the A725 saved 0.01%, within the variation of the control.  The chosen files preserved the allocation and release counts.  Median peak process memory differed by at most 12 KiB.  These measurements cover the two held-out inputs.  The files, search, and raw measurements remain private.  The [public examples](translation.md#examples) include separate reproducible measurements.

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

For a single edit, the [scope check](../../tests/translation/Inspect.lean) requires the exact encoding of the O3 module with one changed body.  The function must have one export and a body distinct from all other defined functions.  [`Translation.replace`](../../tests/TestSupport/Translation.lean) replaces every matching body, so a second match would change a second function.  A different encoding of the locals also fails the check.

The other rule, `loop-length`, checks a specific computation.  [`Translation.loops`](../../tests/TestSupport/Translation.lean) compares the proposed body with the result of the public loop rewrite followed by interval folding.  A producer can choose which export to change, as in the [XOR example](translation.md#examples) that leaves the product loop intact.

## Extending the search or the proof

| Proposed change | Work required |
|---|---|
| Choose another export, workload, or target for an existing rule | The choice can stay private.  The public check accepts `loop-length` or `scale-add` against O3.  One rule can justify several edits within one body. |
| Combine rules or change several functions | [`make translation-chain`](#combining-entries) constructs the proof for the ordered list.  `make translation-check` also checks the [handwritten composition](../../tests/translation/Combined.lean). |
| Introduce a rewrite beyond the public rules | Recipients need a public body proof.  Extending `make translation-file` requires reviewed changes to the [proof generator](../../tests/translation/file.py) and [statement audit](../../tests/translation/Audit.lean), with tests that reject incorrect edits. |

The [public VKB entry](../../VKB/entries/wasm-file-pairs/README.md) explains the proof obligations.  `Context.Same` covers all states and fuel values under [the step relation](../../LeanExe/Optimization/Simulation.lean), which permits different diagnostic messages when both executions report `Invalid`.  `Translation.Single` fixes the scope of a single replacement.  `Translation.file` composes module equivalence with the O3 proof and proves that encoding produces the supplied bytes and decoding recovers the module.  [Replay and the audits](translation.md#what-the-recipient-verifies) check the proof, its axioms, the file literals, and the named specifications with their original premises and postconditions.  The axiom walk permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Deciding where to use an edit

The file theorem gives no execution-time bound.  The [performance plan](../performance.md#one-iteration) compares call time against O3 and the runtime profile, measures variation on identical files, and records memory use and allocation counts separately.  For the published `calls` edit on 131,072 words, [call time relative to runtime](translation.md#execution-results) fell by 9% on two Ryzen machines and rose by 34% on the X925 and 13% on the A725.

`make translation-bench` checks and times the four fold examples.  [`make translation-trials`](trials.md) covers a recurrence, a nested loop, and the Drone planner.  Both targets use fixed inputs and [batch proofs](batches.md) for the warm-up and timed calls.  For a new workload the proof must cover its argument placement, ownership conditions, and heap bound.
