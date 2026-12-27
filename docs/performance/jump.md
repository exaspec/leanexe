# Comparing two exports of the same file

The [linear congruential generator](../../Library/Random/Lcg/Program.lean) and [xorshift](../../Library/Random/Xorshift/Program.lean) each export two ways to compute the state after `n` steps.  `advance` runs the recurrence `n` times.  `jump` makes 64 passes, one per bit of `n`.  Each pass squares the current map and includes the current power in the result when the bit is set.  The linear congruential generator (LCG) represents the map by two coefficients.  Xorshift uses 64 columns of 64 bits each.

## Agreement and resource bounds

For each [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the proof establishes that both exports return the same word for every 64-bit seed and step count.  Each call starts in a fresh instance.  The [LCG specification](../../Library/Random/Lcg/Master.lean) uses iteration modulo 2⁶⁴.  The [xorshift specification](../../Library/Random/Xorshift/Master.lean) uses iteration on bit vectors.

The proof keeps the two heap bounds separate.  Both `advance` calls and the LCG `jump` leave the heap pointer at its initial value of 4,096.  The xorshift `jump` allows [36,920 bytes of growth](../../Library/Random/Xorshift/Verified.lean).  The kernel checks that the initial store has room in each file.

[`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives a fuel threshold for each call.  At or above both thresholds, the returned words agree.  A [Wasm rewrite](../../LeanExe/Optimization/README.md#proof-boundary-and-extension) must preserve the outcome at every fuel value, including exhaustion, and the effects on the store.  The caller selects the export.

## Checked example

After `make build`, `make opt-master` emits both files under `build/optimized/Oruntime/` and checks the [proofs of agreement](../../tests/memory/Master.lean).

The lemma `agree` transfers both [master theorems](masters.md) to the same decoded module.  It applies `result` to each theorem to obtain a function satisfying the relation and a proof that the export computes it from the initial store.  Uniqueness of the result identifies the two functions.
