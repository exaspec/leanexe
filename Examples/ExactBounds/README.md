# ExactBounds: affine bounds on ReLU and the range of a Lipschitz function

The module `build/verified/exactBounds.wasm` has two application functions, `reluBounds` and `lipschitzRange`, in addition to the runtime's `alloc` and `release`.  `reluBounds` decides whether a proposed pair of lines bounds `max(0, x)` from below and above at every real point of an interval.  `lipschitzRange` returns the smallest closed interval that covers the values at the points of `[0, h]` of all functions that take the value `A` at 0 and `B` at `h` and have the Lipschitz bound `M` on `[0, h]`.  The interval covers the union of those functions' ranges, which differ from one function to another, and `values_eq` shows that the union is the whole interval.  Both functions compute in integers, and theorems over the reals state what each result means for every input word.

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

The verified compiler adds the runtime's `alloc` and `release`, functions 0 and 1, to every module and exports them with the globals `allocCount` and `freeCount` and the memory.  `reluBounds` and `lipschitzRange`, functions 2 and 3, neither call them nor change the store.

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
| `exists_admissible_iff` | Existence: for `h ≥ 0` and `M ≥ 0`, an admissible function exists exactly when `abs(B - A) ≤ M h`. |
| `upper_attained`, `lower_attained` | Attainability: for compatible data, `min (A + M x) (B + M (h - x))` reaches `upperEnd` and `max (A - M x) (B - M (h - x))` reaches `lowerEnd` at a point of `[0, h]`, and both functions are `M`-Lipschitz on all of ℝ. |
| `range_sharp` | `IsLeast (Values A B h M) lowerEnd` and `IsGreatest (Values A B h M) upperEnd`, so `[lowerEnd, upperEnd]` is the smallest closed interval that covers the values. |
| `values_eq` | Exact range: for `h ≥ 0`, `M ≥ 0`, and `abs(B - A) ≤ M h`, `Values A B h M = Set.Icc lowerEnd upperEnd`.  The two extremal functions take `A` at 0 and are continuous, so the intermediate value theorem from 0 to the point of each end gives every value between `A` and that end. |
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

Each theorem of the example depends on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.  Each module prints the axiom reports of its main theorems when it builds: the mathematics, the program equalities, the compilation's `compiled.bytes`, `compiled.validity`, `interface`, call theorems, and examples, and the file module's file theorems and `exactBounds_wasm`.  The compiler also generates `compiled.reluBounds.native` and `compiled.lipschitzRange.native` for the module's translation to C.  [The reviews](review.md) record five independent readings of the statements against the request, and [the journal](journal.md) records the run.

## Building, running, and testing

From the repository's root, these commands build and check the example in a clean checkout:

```sh
lake -R -K leanThreads=1 build Examples.ExactBounds.Compiled verified-cases
make build/tools/leanexe-wasmtime-host
make file-exactBounds cases-exactBounds
```

The first command builds the modules with the kernel's checks, as `make build` does, and the case executable, after the dependencies that a clean checkout lacks; `-R` elaborates the configuration again, so an earlier fast build of the checkout does not carry over.  The second builds the Wasmtime host, the prerequisite of the cases, after it downloads the C API of Wasmtime 44.0.0 and checks its pinned SHA-256, with `curl` and a C compiler.  The third writes and validates `build/verified/exactBounds.wasm`, 2,232 bytes, with `wasm-tools`, checks the file theorems and `exactBounds_wasm` against it, and runs the module in Wasmtime on the inputs of [the cases](Cases.lean), 1,322 calls of `reluBounds` and 925 of `lipschitzRange`, against native Lean, with `uv`.  The cases include the examples below, every argument with high bits set, the boundary where `B - A` equals `M h` or `-M h` and one unit beyond, and grids over a few values of each argument.

The optional native check translates the module to C, compiles it with CompCert 3.18, and runs the same cases:

```sh
make native-verified-exactBounds
```

It uses `ccomp` and `clightgen` from `PATH`, or the programs that the environment variables `CCOMP` and `CLIGHTGEN` name, with `CCOMP_STDLIB` naming the runtime directory of a CompCert built in its source tree, as `tests/native/verified.sh` states.  The CompCert 3.18 tree that ran this check reports version 3.17 from `ccomp -version`.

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
| The first input with bit 32 added to `b`: status 3 takes precedence | `4294901760 65536 32768 4294983680 32768 32768` | `3` |
| `[-32768 + 2^-16, 32768 - 2^-16]`, lower `-32768`, upper `x + 32768 - 2^-16` | `2147483649 2147483647 0 2147483648 65536 2147483647` | `0` |
| The same on `[-32768, 32768 - 2^-16]`: the upper line misses by `2^-16` at `l` | `2147483648 2147483647 0 2147483648 65536 2147483647` | `2` |

| `lipschitzRange` input | Words `A B h M` | Output | Signed numerators and ends |
|---|---|---|---|
| `A = 0`, `B = 1`, `h = 2`, `M = 1` | `0 65536 131072 65536` | `0 18446744069414584320 12884901888` | `-2^32` and `3 · 2^32`: `[-0.5, 1.5]` |
| Raw `A = B = 0`, `H = M = 1` | `0 0 1 1` | `0 18446744073709551615 1` | -1 and 1: `[-2^-33, 2^-33]` |
| Incompatible: `abs(B - A) = 3 > M h = 2` | `0 196608 131072 65536` | `2 0 0` | |
| `abs(B - A) = M h = 1` | `0 65536 65536 65536` | `0 0 8589934592` | 0 and `2^33`: `[0, 1]` |
| `abs(B - A)` one unit above `M h` | `0 65537 65536 65536` | `2 0 0` | |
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

A JavaScript caller passes each argument as a `BigInt` of its low 32 bits and receives the `i64` results as signed `BigInt`s, three of them in an array for `lipschitzRange`.  The module has no imports.  `fixed` below rejects an input that is not a multiple of `2^-16` or that lies outside `[-32768, 32768 - 2^-16]` before any conversion, and `end` writes a numerator over `2^33` as an exact decimal in `BigInt` arithmetic, since the conversion of an arbitrary `i64` to a `Number` can round.

```js
import { readFileSync } from 'node:fs';

const { instance } = await WebAssembly.instantiate(readFileSync('build/verified/exactBounds.wasm'));
const { reluBounds, lipschitzRange } = instance.exports;

// The argument word of a fixed-point input with 16 fractional bits.  Multiplication by 2^16 is
// exact for a double, so the test rejects every value that is not a multiple of 2^-16 or that
// lies outside [-32768, 32768 - 2^-16] before any conversion.
function fixed(x) {
  const scaled = typeof x === 'number' ? x * 65536 : NaN;
  if (!Number.isInteger(scaled) || scaled < -(2 ** 31) || scaled > 2 ** 31 - 1)
    throw new RangeError(`${x} is not a fixed-point input with 16 fractional bits`);
  return BigInt.asUintN(32, BigInt(scaled));
}

// The exact decimal of the numerator n over 2^33, in BigInt arithmetic: n / 2^33 = n 5^33 / 10^33.
function end(n) {
  const digits = ((n < 0n ? -n : n) * 5n ** 33n).toString().padStart(34, '0');
  const fraction = digits.slice(-33).replace(/0+$/, '');
  return (n < 0n ? '-' : '') + digits.slice(0, -33) + (fraction ? '.' + fraction : '');
}

console.log(reluBounds(fixed(-1), fixed(1), fixed(0.5), fixed(0.25), fixed(0.5), fixed(0.5)));
for (const [status, lo, hi] of [lipschitzRange(fixed(0), fixed(1), fixed(2), fixed(1)),
    lipschitzRange(0n, 0n, 1n, 1n)])
  console.log(status, lo, hi, end(lo), end(hi));
console.log(reluBounds(-65536n, 65536n, 0n, 0n, 65536n, 0n));
for (const x of [0.1, 32768, NaN])
  try { fixed(x); } catch (e) { console.log(e.message); }
```

Saved as a `.mjs` file and run with Node 24 from the repository's root, it prints the lines below.  The fourth line is status 3 for -1.0 passed sign-extended, whose high bits are set, and the last three are the rejections of `fixed`.

```
2n
0n -4294967296n 12884901888n -0.5 1.5
0n -1n 1n -0.000000000116415321826934814453125 0.000000000116415321826934814453125
3n
0.1 is not a fixed-point input with 16 fractional bits
32768 is not a fixed-point input with 16 fractional bits
NaN is not a fixed-point input with 16 fractional bits
```

## Limits

The theorems state the results of the WebAssembly module under the semantics of the verified compiler's model, and the cases test the emitted file in Wasmtime and in its C translation.  `Runs false` states that every run with enough fuel returns, with no bound on the fuel; the two functions are straight-line code of `i64` arithmetic, comparisons, and `if`, with no loop or call.  Validity and the absence of data segments exclude the files that an engine rejects at compilation or instantiation, which the model's decoder and interpreter would otherwise accept.  In the model, instantiation is `Wasm.Module.initialStore`, which skips an active data segment that does not fit in the memory where an engine traps; this module has no data segment, no start function, no element segment, and constant globals, and no theorem states that an engine's instantiation of the file succeeds.  The fuel bound of `Runs` may depend on the inputs, and no theorem states a uniform bound; the statements do not model an engine's implementation limits, and they concern the bytes that Lean read when it checked the file module.  The theorems do not cover a host's conversion of arguments: a caller that sign-extends a negative input gets status 3, as the request requires.  The cases compare the module with native Lean, and the theorems relate native Lean's program to the specification.
