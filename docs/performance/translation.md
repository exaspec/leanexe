# Public proofs for externally optimized Wasm files

A producer can keep its optimizer and its verification knowledge base (VKB) private.  The recipient needs the source declaration, its proofs, the proposed file, and a public proof relating the two.  Comparing the binaries reveals the selected changes.  The proof can disclose an arithmetic identity, an invariant, or an intermediate program.  The search code, discarded candidates, cost model, and measurements can stay with the producer.

## Examples

The [public check](../../tests/translation/check.py) starts from a LeanExe checkout and four Wasm files.  After `make build`, `make translation-check` emits the canonical and O3 inputs, checks the proofs, and runs the cases.  The compiler and the built-in profiles retain their existing behavior.

| Public file and proof | Registered module | Change from O3 | Named transfers | Cases |
|---|---|---|---:|---:|
| [Reductions](../../tests/translation/Reductions.wasm) · [Proof](../../tests/translation/Reductions.lean) | `libwordreductions` | Remove a repeated length check in `xorArray`.  Leave `productArray` unchanged. | 6 | 75 |
| [Folds](../../tests/translation/Folds.wasm) · [Proof](../../tests/translation/Folds.lean) | `folds` | Apply the same rule to XOR in a second module. | 4 | 70 |
| [Inline](../../tests/translation/Inline.wasm) · [Proof](../../tests/translation/Inline.lean) | `fold` | In `calls`, replace a call computing `5x + 1` with a shift and two additions. | 23 | 108 |
| [Combined](../../tests/translation/Combined.wasm) · [Proof](../../tests/translation/Combined.lean) | `fold` | Keep the change to `calls`.  In `words`, remove a length check and replace multiplication by three with a shift and addition. | 23 | 108 |

The first pair uses a [public loop rule](../../LeanExe/Optimization/IntegerLoops.lean) on one export.  The runtime profile applies the rule to both XOR and product.  The second pair uses a [new arithmetic proof](../../tests/TestSupport/Scale.lean) for multiplication by 2ᵏ + 1 modulo 2⁶⁴.  The second read of the local must yield the original operand.  The block around the shift count in the inlined code preserves fuel exhaustion at the call.  The proof covers every input and fuel value, including invalid operand states.

## What the recipient verifies

1. The [registry](../../tests/verified/modules.txt) identifies the source.  The canonical file theorem identifies its bytes.  The O3 file theorem checks the result of the public recipe on that source.
2. The [body proofs](../../tests/TestSupport/Translation.lean) use instructions read from both files.  For XOR, equality of two successful instruction encodings identifies the proposed body with the result of the selected rule.  For `words`, the shift proof starts at the body produced by the length rule.  Replacing a body changes every occurrence of that body.  A producer that wants to change only one function needs a unique match or a different proof.
3. `Context.correct` lifts the edits to the entire module, including internal and recursive calls.  `Equivalent.trans` composes that result with the O3 proof.  The [file theorem](../../Verified/Memory/Optimized.lean) proves that the module encodes to the delivered bytes and that those bytes decode to the same module.  Separate theorems prove Wasm typing for the O3 and proposed modules.
4. LeanChecker replays each proof in a fresh process with the same Lean kernel.  The [axiom walk](../../tests/verified/AllAxioms.lean) permits only `propext`, `Classical.choice`, and `Quot.sound`.  The [statement check](../../tests/translation/Audit.lean) compares both byte literals with the files and each named specification with its source, preserving the binders, premises, and postcondition.  The [shared audit](../../tests/TestSupport/ArtifactAudit.lean) requires the exact recipe for built-in profiles.
5. The reductions file also inherits the [three mathematical specifications](../../Library/Numerics/Reductions/Word/Master.lean) and the [session proof](../../tests/TestSupport/WordSession.lean).  The latter starts at the decoded file’s initial store and proves continued ownership of one array through any number of cycles of sum, product, and XOR.

The recipient controls the Lean declarations and proof code that run during elaboration.  A third party can supply Wasm data for a supported proof.  A new proof method requires review of its Lean code.  The [VKB entry](../../VKB/entries/wasm-file-pairs/README.md) describes the reusable steps.  Wasmtime, the host, and the timers run outside Lean.

## Test results

The four files differ from the outputs of O0, O1, O2, O3, Os, and runtime for their respective sources.  All 56 named transfers passed.  The two files for `fold` transfer the same 23 source theorems to different outputs.  The 361 cases per version include two expected traps.  The canonical, O3, and proposed files agreed on all results.  Across the 359 normal returns, each version recorded 581 allocations and 152 releases.  The driver compares the counter sequence per export and writes `build/translation/checked.json` after all checks pass.

Changing `i64.xor` to `i64.or` and renaming an export both passed Wasm validation.  The byte audit and the file proofs rejected each change.  Lean also [proved the mismatches](../../tests/translation/Rejection.lean).  The statement check rejected a different registered source, a missing session proof, and a theorem with an extra premise of `False`.  The last theorem passes the kernel with that premise.

## Timing

On Linux, `make translation-bench BENCH_CORE=2` runs the public check, verifies the [runtime files](../../tests/translation/Runtime.lean), and measures all three versions on CPU 2.  All ten files have proofs of Wasm typing, equivalence to the source module, and the decoding equation.  The [driver](../../tests/performance/translation.py) checks that the bytes still match the proofs.  It writes the measurements and a CSV summary under `build/translation/`.

The [batch proofs](../../tests/TestSupport/TranslationBatches.lean) apply to every array up to the stated length and every seed for `words`.  Each proof starts at the initial store of the decoded file and includes the warm-up and every timed call.  The host places a fresh array before each call.  The [placement proof](batches.md) bounds the heap pointer after placement and at return.

| Inputs | Words | Timed calls | Heap bound in bytes |
|---|---:|---:|---:|
| Reductions | 4,096 | 256 | 8,439,864 |
| Reductions | 131,072 | 32 | 34,608,952 |
| Folds, Inline, Combined | 131,072 | 16 | 17,830,840 |

The [inputs and expected results](../../tests/translation/Inputs.lean) come from Lean.  The [host](../../hosts/wasmtime-host.c) times the Wasmtime call, excluding argument placement.  The driver checks the count and last result of each batch and reads the allocation and release counters in a separate single call.  Process time includes startup, input reads, placement, warm-up, the timed calls, output, and teardown.  Peak resident memory covers the whole process.  Separate runs measure validation and compilation with serialization.

Each trial uses all 24 orders of O3, runtime, the proposed file, and a second run of the O3 file.  The second trial visits the orders in reverse.  A paired change is `100 × (proposed / baseline − 1)`.  For each CPU and metric, the threshold is the largest absolute median change between the two O3 runs across inputs and trials.  The summary counts a difference as repeatable when both trial medians exceed that threshold in the same direction.
