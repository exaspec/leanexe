# ExactBounds: affine bounds on ReLU and the range of a Lipschitz function

The module `build/verified/exactBounds.wasm` has two application functions, `reluBounds` and `lipschitzRange`, in addition to the runtime's `alloc` and `release`.  `reluBounds` decides whether a proposed pair of lines bounds `max(0, x)` from below and above at every real point of an interval.  `lipschitzRange` returns the smallest closed interval that covers the values at the points of `[0, h]` of all functions that take the value `A` at 0 and `B` at `h` and have the Lipschitz bound `M` on `[0, h]`.  The interval covers the union of those functions' ranges, which differ from one function to another, and `values_eq` shows that the union is the whole interval.  Both functions compute in integers, and theorems over the reals state what each result means for every input word.  [The grid theorems](#interval-measurements-on-a-grid) give the exact range on each cell of a uniform grid of the functions that meet interval measurements at its nodes with a Lipschitz bound, through `lipschitzRange` on adjusted pairs of nodal values.  [The theorems on passing bounds](#lipschitz-bounds-that-pass) give the Lipschitz bounds for which such a function exists and every such function stays within a radius `r` on `[0, 1]`, with a finite test of their ends.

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

Each theorem of the example depends on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.  Each module prints the axiom reports of its main theorems when it builds: the mathematics, the program equalities, the compilation's `compiled.bytes`, `compiled.validity`, `interface`, call theorems, and examples, and the file module's file theorems and `exactBounds_wasm`.  The compiler also generates `compiled.reluBounds.native` and `compiled.lipschitzRange.native` for the module's translation to C.  [The reviews](review.md) record the independent readings of the statements against the requests, and [the journal](journal.md) records the runs.

## Interval measurements on a grid

[The grid mathematics](Grid.lean) states the exact range on each cell of a uniform grid of `[0, 1]` of the functions known through interval measurements at the nodes and a Lipschitz bound, and relates it to `rangeResult`, the specification of `lipschitzRange`.  The grid has `n` cells of width `h`.  The theorems about feasibility, cell values, and bounds, and the word and call theorems built on them, take the hypothesis `n h = 1`, which gives `n > 0` and `h > 0` (`grid_pos`).  The lemmas about the envelopes alone, `envelopes_admissible`, `envelopes_attain`, `adjusted_compatible`, `lower_status`, and `upper_status` among them, take at most `h ≥ 0`.  `GridAdmissible n h M a b e` states that `a i ≤ e (i h) ≤ b i` for every natural `i ≤ n` and that `|e x - e y| ≤ M |x - y|` for all `x` and `y` in `[0, 1]`, for a function `e` on ℝ that is unconstrained outside `[0, 1]`.  The data `a` and `b` are functions on ℕ, so that a caller can pass the values of an array, and `data_congr` shows that only the entries at `i ≤ n` matter.  `Feasible` states that an admissible function exists, and `CellValues n h M a b i` is the set of the values at the points of the closed cell `[i h, (i + 1) h]` of all admissible functions.

The lower envelope `lowerEnv n h M a x` is the maximum over every node `j ≤ n` of `a j - M |x - j h|`, and the upper envelope `upperEnv n h M b x` is the minimum of `b j + M |x - j h|`, so both take distant measurements into account.  `PairCompatible` states `a i ≤ b j + M |i h - j h|` for every ordered pair of indices `i, j ≤ n`, and its pairs `i = j` require `a i ≤ b i`.  The table writes `L i` and `U i` for the envelopes' values at node `i`.

| Theorem | Statement |
|---|---|
| `feasible_iff` | For `M ≥ 0`, `M = 0` included, `Feasible` holds exactly when `PairCompatible` does. |
| `feasible_iff_nodes` | `Feasible` holds exactly when `L i ≤ U i` at every node. |
| `feasible_slope_zero` | For `M = 0`, `Feasible` holds exactly when `a i ≤ b j` for all `i, j ≤ n`. |
| `lowerEnv_lipschitz`, `upperEnv_lipschitz` | Both envelopes are `M`-Lipschitz on ℝ, for any data. |
| `envelopes_admissible`, `envelope_bounds`, `point_sharp` | Under the criterion both envelopes are admissible, every admissible function lies between them on `[0, 1]`, and at each point of `[0, 1]` they are the least and the greatest admissible values. |
| `adjusted_compatible` | `abs(L (i + 1) - L i) ≤ M h` and `abs(U (i + 1) - U i) ≤ M h`, so each adjusted pair has an `Admissible` function, for any data, feasible or not. |
| `envelopes_attain` | Under the criterion, the lower envelope is an admissible function that takes `L i` and `L (i + 1)` and reaches `lowerEnd (L i) (L (i + 1)) h M` at a point of cell `i`, and the upper envelope is one that takes `U i` and `U (i + 1)` and reaches `upperEnd (U i) (U (i + 1)) h M`. |
| `cell_sharp` | Under the criterion and for `i < n`, `lowerEnd (L i) (L (i + 1)) h M` is the least and `upperEnd (U i) (U (i + 1)) h M` the greatest element of `CellValues`. |
| `cell_values_eq` | Under the criterion and for `i < n`, `CellValues` is the closed interval between those ends. |
| `cell_values_empty` | Without the criterion every cell's `CellValues` is empty, so no least or greatest value exists. |
| `bound_iff` | `BoundCriterion r`, the pair criterion with `-r ≤ lowerEnd (L i) (L (i + 1)) h M` and `upperEnd (U i) (U (i + 1)) h M ≤ r` on every cell, holds exactly when an admissible function exists and every admissible function has `abs(e x) ≤ r` on `[0, 1]`. |

The lower envelope is one admissible function that takes both adjusted lower nodal values `L i` and `L (i + 1)` and attains the least value of the cell, and the upper envelope is one that takes `U i` and `U (i + 1)` and attains the greatest (`envelopes_attain`, `cell_sharp`).  Other admissible functions can attain either extreme as well, and in some data one function attains both.  One admissible function need not attain both the least and the greatest value of a cell, however: with `M = 0` every admissible function is constant on `[0, 1]`, and `slope_zero_no_single_function` shows a cell with the range `[1, 2]` whose ends no single function attains.  `cell_values_eq` joins the two envelopes by their convex combinations, which are admissible, and the intermediate value theorem along that path gives every value between the ends.  On cell `i`, `lowerEnv_cell_le` bounds the lower envelope above by the larger of the lines of slopes `-M` and `M` through `L i` and `L (i + 1)`, `lowerEnd_le_lowerEnv` bounds it below by `lowerEnd (L i) (L (i + 1)) h M`, and `crossing` gives a point of the cell where both lines lie at or below that value.

The same module states the results of `rangeResult` on words that `Fits` and whose `val`s are the adjusted values, `h`, and `M`.  `lower_status` and `upper_status` give `Compatible` and status 0 for any data, so the status of `lipschitzRange` on the adjusted pairs carries no information about feasibility, which needs a separate test of the criterion or of its nodal form.  Under the criterion, `lower_result` states that the signed integer of the `lo` word of the lower pair's result, over `2^33`, is the least value of the cell, and `upper_result` states the same of the `hi` word of the upper pair's result and the greatest value.  The other end of each result is in general not an extreme of the cell, as `distant_words` shows.  `bound_iff_results` states the bound criterion on arrays of adjusted words read at natural indices, with the nodal test `val (lw i) ≤ val (uw i)` in place of the pair criterion and no premise of feasibility.

[The call theorems](GridCall.lean) carry these results to function 3 of the module.  `range_call` states that a call from any store on any four words returns without a trap the words of `rangeResult` and leaves the store unchanged, so with `lower_status` and `upper_status` the call on an adjusted pair returns status 0 for feasible and infeasible data alike.  Under the pair criterion, `lower_call` and `upper_call` add that the returned `lo` of the lower pair and `hi` of the upper pair, over `2^33`, are the cell's least and greatest values.

[The cases](GridExamples.lean) check the theorems on small data.  Each envelope value follows from `lowerEnv_eq_of` or `upperEnv_eq_of` with every term computed, and each result of `lipschitzRange` on words from kernel evaluation.  The cases state the `val` of each nonzero word that they pass and the integer of each nonzero result word that they compare.

| Theorem | Data | Result |
|---|---|---|
| `distant_tightens`, `distant_words` | `n = 2`, `M = 1`: `[-1, 1]`, `[-1, 1]`, `[0, 0]`, and the same with `[-10, 10]` at node 2 | Cell 0 has the range `[-1, 1]`, and `[-5/4, 5/4]` with the wider interval at node 2.  The words of the two calls give -1 and 1, and the lower call's `hi`, -1/2, is not the greatest value. |
| `two_sided_distant` | `n = 4`, `M = 1`: `[0, 1]`, `[-4, 4]` at nodes 1 to 3, `[-1, 0]` | The four cell ranges.  On cell 2 the lower end comes from node 0 and the upper end from node 4.  An envelope from each node's neighbors and sweeps in one direction, computed outside Lean, give other ranges there. |
| `adjacent_not_global` | `n = 2`, `M = 1`: `[0, 0]`, `[0, 2]`, `[2, 2]` | Each adjacent pair of nodes admits a function and no function meets all three.  Both calls of cell 0 return status 0, with `lo = 1` above `hi = 1/2`. |
| `adjacent_not_global_slope_zero` | `n = 2`, `M = 0`: `[0, 1]`, `[1, 2]`, `[2, 3]` | The same failure with `M = 0`. |
| `diagonal_needed` | `n = 1`, `M = 1`: `[1, 0]`, `[0, 0]` | Every pair `i ≠ j` passes, the cell's ends `[0, 1/2]` are ordered, both calls return status 0, and no function exists. |
| `ordered_ends_infeasible` | `n = 2`, `M = 2`: exact values -1/2, 1, 1 | The intervals are nonempty, the adjusted words give status 0 and ordered ends on both cells, and no function exists. |
| `slope_zero_cell`, `slope_zero_no_single_function` | `n = 2`, `M = 0`: `[0, 2]`, `[1, 3]`, `[0, 2]` | Cell 0 has the range `[1, 2]`, and no admissible function attains both ends. |
| `threshold_example`, `threshold_words` | `n = 2`: `[-1/100, 1/100]` at every node | The bound criterion holds at `r = 149/10000` for `M = 1/100` and fails for `M = 2/100`, where an admissible function exceeds `r`.  For a result word's integer `z`, the comparisons of `z / 2^33` with `∓149/10000` are `z ≤ 127990025` and `-127990025 ≤ z`. |
| `one_cell_point_data` | `n = 1`, `h = 1`, exact values `A` and `B` | `CellValues` equals the two-point `Values A B 1 M`. |

The word theorems require the `val` of each word to equal the adjusted value exactly.  `val hw = h` requires `n` to divide `2^16`, and the adjusted values contain the products `M |i - j| h`, which can need more than 16 fractional bits.  No theorem covers words rounded from such values, and rounding the two values of a pair independently can make their difference exceed `M h`, which gives status 2: with `M = 2^-16` and `h = 1/2`, the values 0 and `-2^-17` differ by `M h`, and rounding the second down to `-2^-16` doubles the difference.  The theorems do not state how a caller computes the envelopes or tests the criterion, and they write the right node of cell `i` as `((i + 1 : ℕ) : ℝ) * h`, which `simp` rewrites to another form.  [The relative form](#endpoints-in-units-of-the-grid) removes both requirements.  The grid adds no export, so the emitted file and its cases are unchanged.  `lake -R -K leanThreads=1 build Examples.ExactBounds.GridCall Examples.ExactBounds.GridExamples` builds the grid modules, which [the examples' compiled roots](../Verified.lean) import, so that `make build` checks them.

## Endpoints in units of the grid

[The relative form](Relative.lean) calls `lipschitzRange` on a normalized cell, which removes both requirements of the word theorems above.  For a grid of `n` cells, a caller holds each endpoint value as an integer `a` in units of `1/(65536 n)`, in which every adjusted value of data with 16 fractional bits is an integer: a measurement contributes `n` times its integer, and `M |i - j| h` contributes `raw m |i - j|`.  Scaling both coordinates by `n` gives the cell the width 1, the word `65536`, and keeps the slope bound, and subtracting the left endpoint `a` puts it at 0, so that the right endpoint `b` becomes `b - a` in units of `2^-16`, which `delta a b` holds as a word whenever `-2^31 ≤ b - a < 2^31`.  The word holds `b - a` modulo `2^32`, so a larger difference can return status 0 with the ends of another difference, and the premise on `b - a` stays in the theorem.  `triple a b m` is `lipschitzRange 0 (delta a b) 65536 m`, and `recover a w`, `131072 a` plus the signed integer of `w`, adds the left endpoint back in units of `1/(2^33 n)`.

| Theorem | Statement |
|---|---|
| `exact_result` | For a slope word `m` with no high bits and `abs(b - a) ≤ raw m`, `triple a b m` has status 0, and `recover a` of its `lo` and `hi` are `65536 (a + b - raw m)` and `65536 (a + b + raw m)`. |
| `fits_delta`, `raw_delta` | `delta a b` has no high bits, and its integer is `b - a` when `-2^31 ≤ b - a < 2^31`. |
| `negative_limit` | `b - a = -(2^31 - 1)`, the negative of the greatest slope word, with `a = 3`: status 0 and the recovered ends, and status 2 one unit beyond. |
| `positive_limit` | `b - a = 2^31 - 1 = raw m`, with `a = 5`: status 0 and the recovered ends, and status 2 one unit beyond, with a smaller slope word, with the difference 8 and the slope word 7, and with the difference `2^31`, whose word holds `-2^31`. |
| `large_offset` | `a = 2^100`, far beyond a signed 64-bit word, and `b = a + 5`, with the slope word 7: status 0 and the recovered ends. |
| `straddling_offsets` | `a = 2^100 - 2` and `a = -2^100 - 2`, with `b = a + 5` on the other side of a multiple of `2^32`: status 0 and the recovered ends. |
| `half_tick` | Two cells, the slope word 1, and a middle value half a tick below 0, which is -1 in units of `1/(65536 · 2)`: the recovered lower end of cell 0 is `-131072`, which is `-2^-17` over `2^33 · 2`. |

Over `2^33 n`, the recovered ends are `(A + B ∓ M h) / 2` for `A = a/(65536 n)`, `B = b/(65536 n)`, `h = 1/n`, and `M = raw m / 65536`, which are `lowerEnd` and `upperEnd` of the cell's endpoint values.  For an adjusted pair under the pair criterion they are therefore the ends that `cell_sharp` states, a relation that the module leaves, with the scaling to the reals and the WebAssembly call, to the caller's proofs.  The offset `a` is an unbounded integer and only `b - a` passes through a word, so the ends hold for any offset, and the hypothesis `0 ≤ raw m` of `exact_result` follows from `abs(b - a) ≤ raw m`.  `lake -R -K leanThreads=1 build Examples.ExactBounds.Relative` builds the module, which [the examples' compiled roots](../Verified.lean) import.

## Lipschitz bounds that pass

[The theorems on passing bounds](Slopes.lean) state, for the grid of the previous sections with `n h = 1`, which Lipschitz bounds `M ≥ 0` the interval measurements `[a i, b i]` at the nodes, called readings below, admit with a guaranteed radius `r`.  `PassingSlopes n h a b r` is the set of `M ≥ 0` for which `Feasible n h M a b` holds and every admissible function `e` has `abs(e x) ≤ r` on `[0, 1]`, and `mem_passingSlopes` makes membership equivalent to `0 ≤ M` and `BoundCriterion n h M a b r`.  The theorems conclude about slopes, the envelopes, and the functions `e` that meet or miss the readings: a bound `abs(e x) ≤ r`, a function that exceeds `r`, a function that misses a reading, or a function admissible at one bound and at no smaller one.  No theorem concludes about anything computed from such a function, and every theorem holds for real data and real `r`.

As the slope rises from `M` to `M'`, no term `b j + M abs(x - j h)` of the upper envelope falls and no term of the lower envelope rises.  `upperEnd` of the upper envelope's values at a cell's nodes therefore rises by at least `(M' - M) h / 2`, and `lowerEnd` of the lower envelope's values falls by as much, for any data and any sign of the slopes (`upperEnd_add_le`, `lowerEnd_le_sub`).  Under the pair criterion and for `M ≥ 0` these ends are the cell's greatest and least values (`cell_sharp`).  If the pair criterion holds at a slope, it holds at every larger slope, and if the cells' conditions of `BoundCriterion` hold at a slope, they hold at every smaller slope, so the passing set is empty or a closed interval (`slopes_empty_or_Icc`).  The readings bound the slope from below only: every `M` at or above the least feasible slope is feasible (`feasible_slopes_eq`), and at each such `M` the upper envelope meets the readings with the bound `M` and with no smaller bound (`exists_admissible_not_below`).  A bound on a function's slope is therefore a hypothesis of `bounded_of_slope_le`, which no reading supplies.

The test of proposed ends `L` and `H` consists of equalities and inequalities of the data and of the envelopes' nodal values.  `LeastSlope L` states `0 ≤ L`, the pair criterion at `L`, and `L = 0` or `a i = b j + L abs(i h - j h)` for some distinct `i, j ≤ n`, so that no smaller nonnegative slope meets the pair criterion (`le_of_leastSlope`).  `CellAtRadius M r` states that at the slope `M` some cell `i < n` has `upperEnd` equal to `r` or `lowerEnd` equal to `-r`, so that at every larger slope that end lies outside `[-r, r]`.  `SlopeInterval L H` is `LeastSlope L`, `L ≤ H`, `BoundCriterion` at `H`, and `CellAtRadius` at `H`.

| Theorem | Statement |
|---|---|
| `slopes_eq_Icc` | `LeastSlope L`, `BoundCriterion` at `H`, and `CellAtRadius` at `H` give `PassingSlopes = Set.Icc L H`, which is empty when `H < L`. |
| `least_eq_zero_of_lt` | Under `LeastSlope L`, a slope `H < L` that meets the pair criterion forces `L = 0` and `H < 0`. |
| `slopeInterval_iff` | `SlopeInterval L H` holds exactly when `L ≤ H` and `PassingSlopes = Set.Icc L H`, so the ends of every nonempty passing set meet the test. |
| `slopes_eq_singleton_iff` | `PassingSlopes = {L}` exactly when `SlopeInterval L L` holds. |
| `infeasible_of_reading`, `slopes_eq_empty_of_reading` | An empty reading, `b i < a i`, makes every slope infeasible, and no slope passes. |
| `exceeds_of_least`, `slopes_eq_empty_of_least` | When `BoundCriterion` fails at an `L` that meets `LeastSlope`, every `M ≥ L` is feasible and has an admissible function with `abs(e x) > r` at a point of `[0, 1]`, and no slope passes. |
| `slopes_eq_empty_iff` | No slope passes exactly when a reading is empty or `BoundCriterion` fails at some `L` that meets `LeastSlope`. |
| `not_boundCriterion_iff` | Under the pair criterion, `BoundCriterion` fails exactly when some cell's `upperEnd` exceeds `r` or its `lowerEnd` lies below `-r`. |
| `slopes_empty_or_Icc` | The passing set is empty or `Set.Icc L H` with `L ≤ H`. |
| `feasible_slopes_eq` | Under `LeastSlope L`, the feasible slopes `M ≥ 0` form `Set.Ici L`. |
| `below_least` | Under `LeastSlope L` and for `0 ≤ M < L`, no function is admissible, and for every pair of distinct nodes `i, j` with `a i = b j + L abs(i h - j h)`, every function with the bound `M` on `[0, 1]` that is at least `a i` at node `i` exceeds `b j` at node `j`. |
| `above_greatest` | Under `SlopeInterval L H` and for `M > H`, a function is admissible, and some admissible function has `abs(e x) > r` at a point of `[0, 1]`. |
| `bounded_of_slope_le` | For a passing slope `H`, a function that meets the readings with a bound `M ≤ H` has `abs(e x) ≤ r` on `[0, 1]`. |
| `exists_admissible_not_below`, `readings_do_not_bound_slope` | Under `LeastSlope L` and for `M ≥ L`, the upper envelope at `M` meets the readings with the bound `M` and with no bound `M' < M`, so for `L ≤ M' < M` some function meets them with the bound `M` and not with `M'`. |

A supplied slope can fail while other slopes pass.  Below `L` every function with the supplied bound misses a reading (`below_least`), and above `H` some function that meets the readings exceeds the radius (`above_greatest`), while the passing set is `[L, H]` in both cases.  An empty passing set is a statement about every slope, and `slopes_eq_empty_iff` states that it occurs exactly when a reading is empty, which no slope repairs, or when `BoundCriterion` fails at the least feasible slope, which every larger slope repeats.

The theorems compare real numbers, and a caller who computes `L` and `H` outside Lean proves the test's equalities and inequalities for the data at hand, as the cases do.  When the data and `r` are rational, the ends are rational: `L` is 0 or a quotient `(a i - b j) / abs(i h - j h)`, and `H` solves an equation that is affine in the slope on each range of slopes where the nodes whose terms give the envelopes' nodal values stay fixed.  No theorem states this observation, and no theorem depends on it.

[The cases](SlopesExamples.lean) check the theorems on small data.  Each envelope value at a node follows from `upperEnv_eq_of` or `lowerEnv_eq_of` with a named node whose term reaches it, or from the lemmas for constant data of the grid's cases.  `lake -R -K leanThreads=1 build Examples.ExactBounds.SlopesExamples` builds the cases and `Slopes.lean`, and [the examples' compiled roots](../Verified.lean) import the cases, so that `make build` checks every theorem of both files.

| Theorem | Data | Result |
|---|---|---|
| `one_cell_interval`, `one_cell_singleton`, `one_cell_empty` | `n = 1`: `[0, 0]`, `[1, 1]`; `r` = 2, 1, 9/10 | `[1, 3]`, `{1}`, and the empty set, with every slope from 1 on feasible. |
| `one_cell_sides` | the same, `r = 2` | At 1/2 no function is admissible, so the radius clause holds even for `r = -1`, and 1/2 fails while 1 passes.  At 4 the upper envelope reaches 5/2 at `x = 5/8` and has no bound 3, and 4 fails although every reading lies in `[-2, 2]`. |
| `near_ends` | the same | Candidate ends near the true ends: 5/2 meets `BoundCriterion` with no cell at the radius, 7/2 fails it, 1/2 fails the pair criterion, and 3/2 meets it with no pair at equality. |
| `cell_beyond_grid` | the same | At slope 1 the term of the index `i = n`, whose nodes bound points beyond `x = 1`, reaches the radius, and the test rejects `H = 1`. |
| `outside_unit` | the same | Slope 2 passes, and an admissible function equals 3 at `x = 2`. |
| `lower_side` | `[0, 0]`, `[-1, -1]`; `r = 2` | `[1, 3]`, with `H` from a cell's least value. |
| `empty_reading` | `[1, 0]`, `[0, 0]` | No slope is feasible, and no `L` meets `LeastSlope`. |
| `zero_slope_interval`, `zero_slope_singleton` | `[-1, 1]` at both nodes; `r` = 2, 1 | `[0, 2]` with no pair at equality at 0, and `{0}`.  At -2 the pair criterion holds with a tight pair, and only `0 ≤ L` rejects it. |
| `negative_end`, `negative_radius` | the same; `r` = 1/2, -1 | The witnesses hold at `L = 0` and `H = -1/3`, the passing set is `Set.Icc 0 (-1/3)`, which is empty, and `SlopeInterval` fails.  A negative radius admits no slope. |
| `zero_radius` | `[0, 0]` at both nodes; `r = 0` | `SlopeInterval` holds with `L = H = 0`, and the passing set is `{0}`. |
| `distant_least` | `n = 2`: `[0, 0]`, `[-10, 10]`, `[2, 2]`; `r = 3` | `[2, 4]`, with `L` from nodes 0 and 2, while every node and every adjacent pair meets its constraint at 0.  The reading `[-10, 10]` reaches beyond `[-3, 3]` while these slopes pass. |
| `distant_switch` | `n = 4`: `[1, 10]`, `[-10, 10]`, `[-10, 10]`, `[-10, 0]`, `[-2, -1]`; `r = 6` | `[2, 8]`, with `L` from nodes 0 and 4.  The upper envelope at cell 0's nodes takes node 4's terms at slope 2 and node 3's at slope 8, and node 4's terms reach the radius at 7. |
| `binding_switch` | `n = 2`: `[-2, -2]`, `[0, 2]`, `[1, 1]`; `r = 3` | `[4, 7]`.  At 4 cell 0's least value -2 lies nearest the radius, and it reaches -3 at 8, while cell 1's greatest value reaches 3 at 7.  At 8 `CellAtRadius` holds and `BoundCriterion` fails, and the test rejects the ends 4 and 8. |
| `diagonal_pair` | `[0, 0]`, `[-5, 5]`; `r = 2` | `[0, 2]`: the pair criterion and a diagonal pair at equality hold at 1, and `LeastSlope 1` fails. |
| `node_maximum` | `[-1, 2]`, `[-1, 1]`; `r = 2` | `[0, 1]`, with the radius reached at node 0, where the reading's upper end is 2. |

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
