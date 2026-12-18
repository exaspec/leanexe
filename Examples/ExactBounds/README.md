# ExactBounds: affine bounds on ReLU and the range of a Lipschitz function

The module `build/verified/exactBounds.wasm` exports two functions.  `reluBounds` decides whether a proposed pair of lines bounds `max(0, x)` from below and above at every real point of an interval.  `lipschitzRange` returns the exact range of the values on `[0, h]` of every function with known values at 0 and `h` and a Lipschitz bound `M`.  Both functions compute in integers, and theorems over the reals state what each result means for every input word.

## Inputs, results, and statuses

Each argument is a WebAssembly `i64` whose low 32 bits hold a signed fixed-point number with 16 fractional bits, in two's complement, and whose high 32 bits must be zero.  [The specification](Spec.lean) states this as `Fits w`, `w.toNat < 2^32`; `raw w`, the 32-bit two's complement integer of the low bits; and `val w = raw w / 2^16`.  A negative number is passed by its low 32 bits, so -1.0 is the word `4294901760`, and its sign extension to 64 bits, `18446744073709486080`, has nonzero high bits and is malformed.

| Value | Word | Value | Word |
|---|---|---|---|
| 1.0 | `65536` | -1.0 | `4294901760` |
| 0.5 | `32768` | 0.25 | `16384` |
| `2^-16` | `1` | -2.5 | `4294803456` |
| `-32768`, the least | `2147483648` | `32768 - 2^-16`, the greatest | `2147483647` |

| Export | WebAssembly type | Results |
|---|---|---|
| `reluBounds` | `(param i64 i64 i64 i64 i64 i64) (result i64)` | The status, for the arguments `l, u, a, b, c, d`. |
| `lipschitzRange` | `(param i64 i64 i64 i64) (result i64 i64 i64)` | The status, `lo`, and `hi`, in that order, for the arguments `A, B, h, M`. |

On success, `lo` and `hi` hold the signed numerators of the ends of the range in units of `2^-33`, as 64-bit two's complement words.  The real ends are `lo / 2^33` and `hi / 2^33`.  The numerators are `2^16 (A₁₆ + B₁₆) ∓ M₁₆ H₁₆`, where `A₁₆`, `B₁₆`, `H₁₆`, and `M₁₆` are the integers of the inputs, so half a unit of the product `M h` is exact, and every numerator lies below `2^62 + 2^48` in magnitude.

| Status | `reluBounds` | `lipschitzRange` |
|---|---|---|
| 0 | Well formed, and the claim holds at every real point of `[l, u]`. | Well formed and compatible; `lo` and `hi` hold the ends. |
| 2 | Well formed, and the claim fails at some real point of `[l, u]`. | Well formed, and no function meets the measurements; `lo = hi = 0`. |
| 3 | A word has nonzero high bits, or `val l > val u`. | A word has nonzero high bits, or `h < 0`, or `M < 0`; `lo = hi = 0`. |

Status 3 takes precedence: a malformed input gets 3 whatever its claim or measurements.  A singleton interval, `val l = val u` or `h = 0`, is well formed.

## Mathematical statements

For `reluBounds`, `ReluWellFormed l u a b c d` states that every word fits and `val l ≤ val u`, and `ReluClaim l u a b c d` states `val a · x + val b ≤ max 0 x ≤ val c · x + val d` for every real `x` with `val l ≤ x ≤ val u`, equality allowed.  `reluStatus` is 3 without well-formedness, and otherwise 0 when the claim holds and 2 when it fails.  `relu_claim_iff` in [the mathematics](Math.lean) reduces the claim over the reals to finitely many points.  The slack `max 0 x - (a x + b)` of the lower line is convex with its kink at 0, so its minimum lies at `l`, at `u`, or at 0 when `l ≤ 0 ≤ u`, where the test is `b ≤ 0`.  The slack `c x + d - max 0 x` of the upper line is concave, so the ends suffice.  A lower line can therefore pass at both ends and fail at 0, as the first example below shows.

For `lipschitzRange`, `Admissible A B h M f` states `f 0 = A`, `f h = B`, and `|f x - f y| ≤ M |x - y|` for all `x` and `y` in the closed interval `[0, h]`.  `Values A B h M` is the set of `f t` over every admissible `f` and every `t` in `[0, h]`, and `Compatible a b h m` states that an admissible function exists for the inputs' values.  `lowerEnd A B h M = (A + B - M h) / 2` and `upperEnd A B h M = (A + B + M h) / 2` are the real ends, and `lowerNum` and `upperNum` are the signed numerators that the result words hold.

| Theorem | Statement |
|---|---|
| `admissible_bounds` | Soundness: every admissible function lies in `[lowerEnd, upperEnd]` at every point of `[0, h]`, with no other premise. |
| `exists_admissible_iff` | Existence: for `h ≥ 0` and `M ≥ 0`, an admissible function exists exactly when `|B - A| ≤ M h`. |
| `upper_attained`, `lower_attained` | Attainability: for compatible data, `min (A + M x) (B + M (h - x))` reaches `upperEnd` and `max (A - M x) (B - M (h - x))` reaches `lowerEnd` at a point of `[0, h]`, and both functions are `M`-Lipschitz on all of ℝ. |
| `range_sharp` | `IsLeast (Values A B h M) lowerEnd` and `IsGreatest (Values A B h M) upperEnd`, so `[lowerEnd, upperEnd]` is the smallest closed interval that covers the values. |
| `width_zero` | For `h = 0` and `M ≥ 0`: compatible exactly when `A = B`, and then the only value is `A`. |
| `slope_zero` | For `M = 0` and `h ≥ 0`: compatible exactly when `A = B`, and then the only value is `A`. |
| `lowerNum_div`, `upperNum_div` | `lowerNum / 2^33 = lowerEnd` and `upperNum / 2^33 = upperEnd` at the inputs' values. |
| `reluStatus_spec`, `rangeResult_spec` | The partition by status in both directions, the zero ends on failure, and, on success, the words' integers, the real ends, and the sharp range. |

The soundness theorem assumes the Lipschitz bound only on `[0, h]`, and the functions that attain the ends are Lipschitz on all of ℝ.  The range is therefore the same whether the bound holds on `[0, h]` or on the whole line.

## Theorems about the programs, the calls, and the file

[The program](Program.lean) tests the high bits with `w < 2^32`, extends the sign of the low 32 bits with `(w <<< 32).toInt64 >>> 32`, and computes in `Int64`.  [The proofs](Proof.lean) show that every product, sum, and comparison of the programs equals the operation on the integers, since the inputs lie in `[-2^31, 2^31)`.  [The compilation](Compiled.lean) composes the compiler's generated `pure` theorems with these equalities, and [the file module](File.lean) joins the result to the emitted bytes.

| Theorem | Statement |
|---|---|
| `reluBounds_eq`, `lipschitzRange_eq` | For every word, the program equals `reluStatus` or `rangeResult`. |
| `reluBounds_correct` | Function 2, called from any store with any six words, returns without a trap one result, the status that `ReluOutcome` ties to `ReluWellFormed` and `ReluClaim`, and leaves the store unchanged. |
| `lipschitzRange_correct` | Function 3, called from any store with any four words, returns without a trap the status, `lo`, and `hi` that `RangeOutcome` describes, and leaves the store unchanged. |
| `reluBounds_export`, `lipschitzRange_export` | The exports `reluBounds` and `lipschitzRange` are functions 2 and 3. |
| `compiled.validity` | The module is valid WebAssembly (`Wasm.Encoding.Spec.Validity.Module`): every function body type-checks against its declared type, and the exports of every kind have distinct names.  `Verified.Wasi.Reflect.emitValidity` proves it, as it does for the WASI commands. |
| `interface` | The module has no function imports and no data segment, its exports are the functions `alloc`, `release`, `reluBounds`, and `lipschitzRange` at indices 0 to 3, the globals `allocCount` and `freeCount` at indices 2 and 3, and the memory, and function 2 takes six `i64` values and returns one, and function 3 takes four and returns three.  `compiled.validity` excludes imports of other kinds. |
| `exactBounds_file`, `exactBounds_file_decode` | `build/verified/exactBounds.wasm` holds the encoding of `compiled.module` and decodes to it. |
| `exactBounds_wasm` | The file decodes to `compiled.module`, encodes it under the binary format's grammar (`Wasm.Encoding.Encodes`), and is a valid binary (`Wasm.Encoding.ValidBinary`); the module is valid, has the interface above, and its functions 2 and 3 meet `reluBounds_correct` and `lipschitzRange_correct`. |
| `relu_zero_example` | On `[-1, 1]`, the lower line `x/2 + 1/4` passes at both ends, fails at 0, and gets status 2. |
| `range_unit_example` | On the raw words `A = B = 0` and `H = M = 1`, the result is status 0 with the numerators -1 and 1, the ends `∓2^-33`. |

Each theorem of the example depends on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.  Each module prints the axiom reports of its main theorems when it builds: the mathematics, the program equalities, the compilation's `compiled.bytes`, `compiled.validity`, `interface`, call theorems, and examples, and the file module's file theorems and `exactBounds_wasm`.  The compiler also generates `compiled.reluBounds.native` and `compiled.lipschitzRange.native` for the module's translation to C.  [The reviews](review.md) record four independent readings of the statements against the request, and [the journal](journal.md) records the run.

## Building, running, and testing

```sh
lake build Examples.ExactBounds.Compiled
make emit-exactBounds file-exactBounds
lake build verified-cases
make cases-exactBounds
make native-verified-exactBounds CCOMP=… CLIGHTGEN=… CCOMP_STDLIB=…
```

`make emit-exactBounds` writes and validates `build/verified/exactBounds.wasm`, 2,232 bytes, and `make file-exactBounds` checks the file theorems and `exactBounds_wasm` against it.  `make cases-exactBounds` runs the module in Wasmtime on the inputs of [the cases](Cases.lean), 1,322 calls of `reluBounds` and 925 of `lipschitzRange`, against native Lean, and `make native-verified-exactBounds` runs the same cases on the module's translation to C compiled with CompCert 3.18.  The cases include the examples below, every argument with high bits set, the boundary `|B - A| = M h` in both directions and one unit beyond, and grids over a few values of each argument.

The host prints each result as an unsigned decimal word.  A call has the form below, with the result kind `i64` for `reluBounds` and `list:i64,i64,i64` for `lipschitzRange`:

```sh
build/tools/leanexe-wasmtime-host call build/verified/exactBounds.wasm reluBounds i64 \
  i64:4294901760 i64:65536 i64:32768 i64:16384 i64:32768 i64:32768
build/tools/leanexe-wasmtime-host call build/verified/exactBounds.wasm lipschitzRange \
  list:i64,i64,i64 i64:0 i64:0 i64:1 i64:1
```

The first command prints `2`, and the second prints `0`, `18446744073709551615`, and `1` on three lines.

| `reluBounds` input | Words `l u a b c d` | Output |
|---|---|---|
| `[-1, 1]`, lower `x/2 + 1/4`, upper `x/2 + 1/2`: the lower line passes at both ends and fails at 0 | `4294901760 65536 32768 16384 32768 32768` | `2` |
| The same with `b = 0`: equality at 0 below and at both ends above | `4294901760 65536 32768 0 32768 32768` | `0` |
| `[0, 2]`, both lines `x`: equality at every point | `0 131072 65536 0 65536 0` | `0` |
| Singleton `[1.5, 1.5]`, lower `x`, upper `1.5` | `98304 98304 65536 0 0 98304` | `0` |
| The same with the upper line one unit low | `98304 98304 65536 0 0 98303` | `2` |
| Singleton `[0, 0]`, lower `5x + 2^-16` | `0 0 327680 1 4294770688 0` | `2` |
| `l = 1 > u = -1` | `65536 4294901760 0 0 0 0` | `3` |
| `l` with bit 32 set | `4294967296 65536 0 0 65536 0` | `3` |
| `l` sign-extended to 64 bits | `18446744073709486080 65536 0 0 65536 65536` | `3` |
| The first input with high bits added to `b`: status 3 takes precedence | `4294901760 65536 32768 4295000064 32768 32768` | `3` |
| `[-32768 + 2^-16, 32768 - 2^-16]`, lower `-32768`, upper `x + 32768 - 2^-16` | `2147483649 2147483647 0 2147483648 65536 2147483647` | `0` |
| The same on `[-32768, 32768 - 2^-16]`: the upper line misses by `2^-16` at `l` | `2147483648 2147483647 0 2147483648 65536 2147483647` | `2` |

| `lipschitzRange` input | Words `A B h M` | Output | Signed numerators and ends |
|---|---|---|---|
| `A = 0`, `B = 1`, `h = 2`, `M = 1` | `0 65536 131072 65536` | `0 18446744069414584320 12884901888` | `-2^32` and `3 · 2^32`: `[-0.5, 1.5]` |
| Raw `A = B = 0`, `H = M = 1` | `0 0 1 1` | `0 18446744073709551615 1` | -1 and 1: `[-2^-33, 2^-33]` |
| Incompatible: `|B - A| = 3 > M h = 2` | `0 196608 131072 65536` | `2 0 0` | |
| `|B - A| = M h = 1` | `0 65536 65536 65536` | `0 0 8589934592` | 0 and `2^33`: `[0, 1]` |
| `|B - A|` one unit above `M h` | `0 65537 65536 65536` | `2 0 0` | |
| `h = 0`, `A = B = 1.5` | `98304 98304 0 327680` | `0 12884901888 12884901888` | `[1.5, 1.5]` |
| `h = 0`, `A ≠ B` | `65536 65537 0 327680` | `2 0 0` | |
| `M = 0`, `A = B = -2.5` | `4294803456 4294803456 196608 0` | `0 18446744052234715136 18446744052234715136` | `-2.5 · 2^33`: `[-2.5, -2.5]` |
| `M = 0`, `A ≠ B` | `0 1 196608 0` | `2 0 0` | |
| `h = -1` | `0 0 4294901760 65536` | `3 0 0` | |
| `h = M = -1` with incompatible data: status 3 takes precedence | `0 196608 4294901760 4294901760` | `3 0 0` | |
| `A` with bit 32 set | `4294967296 0 65536 65536` | `3 0 0` | |
| `A` and `B` sign-extended to 64 bits | `18446744073709486080 18446744073709486080 65536 65536` | `3 0 0` | |
| `A = -32768`, `B = h = M = 32768 - 2^-16` | `2147483648 2147483647 2147483647 2147483647` | `0 13835058059577065471 4611686014132355073` | `-2^16 ∓ (2^31 - 1)^2` |
| `A = B = -32768`, `h = M = 32768 - 2^-16`: the least numerator | `2147483648 2147483648 2147483647 2147483647` | `0 13834776584600420351 4611404539155709953` | `-2^48 ∓ (2^31 - 1)^2` |
| `A = B = h = M = 32768 - 2^-16`: the greatest numerator | `2147483647 2147483647 2147483647 2147483647` | `0 13835339534553710591 4611967489109000193` | `2^48 - 2^17 ∓ (2^31 - 1)^2` |

A JavaScript caller passes each argument as a `BigInt` of its low 32 bits and receives `i64` results as signed `BigInt`s, three of them in an array for `lipschitzRange`.  The module has no imports.

```js
import { readFileSync } from 'node:fs';
const { instance } = await WebAssembly.instantiate(readFileSync('build/verified/exactBounds.wasm'));
const { reluBounds, lipschitzRange } = instance.exports;
const fixed = x => BigInt.asUintN(32, BigInt(Math.round(x * 65536)));
console.log(reluBounds(fixed(-1), fixed(1), fixed(0.5), fixed(0.25), fixed(0.5), fixed(0.5)));
const [status, lo, hi] = lipschitzRange(fixed(0), fixed(1), fixed(2), fixed(1));
console.log(status, lo, hi, Number(lo) / 2 ** 33, Number(hi) / 2 ** 33);
console.log(lipschitzRange(0n, 0n, 1n, 1n));
console.log(reluBounds(-65536n, 65536n, 0n, 0n, 65536n, 0n));
```

Node 24 prints `2n`, then `0n -4294967296n 12884901888n -0.5 1.5`, then `[ 0n, -1n, 1n ]`, and then `3n`: the last call passes -1.0 sign-extended, whose high bits are set.

## Limits

The theorems state the results of the WebAssembly module under the semantics of the verified compiler's model, and the cases test the emitted file in Wasmtime and in its C translation.  `Runs false` states that every run with enough fuel returns, with no bound on the fuel; the two functions are straight-line code of `i64` arithmetic, comparisons, and `if`, with no loop or call.  Validity and the absence of data segments exclude the files that an engine rejects at compilation or instantiation, which the model's decoder and interpreter would otherwise accept.  The fuel bound of `Runs` may depend on the inputs, and no theorem states a uniform bound; the statements do not model an engine's implementation limits, and they concern the bytes that Lean read when it checked the file module.  The theorems do not cover a host's conversion of arguments: a caller that sign-extends a negative input gets status 3, as the request requires.  The cases compare the module with native Lean, and the theorems relate native Lean's program to the specification.
