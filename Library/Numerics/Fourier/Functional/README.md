# A linear functional of one continuous Fourier layer

This family encloses `G(z, x) = D + p F(x) + ∫₀¹ (q₀ + q₁ cos 2π(t−x) + q₂ sin 2π(t−x)) F(t) dt` for the layer `F(t) = b + w z(t) + ∫₀¹ (r + a cos 2π(t−s) + c sin 2π(t−s)) z(s) ds`, for every real function `z` with `zlo ≤ z ≤ zhi` on `[0, 1]` and every point `x ∈ [0, 1]`.  The same `z` occurs at the point and under both integrals, so an interval evaluation of the composition encloses `F(x)` and the integrals of `F` independently and loses their cancellation.  The program eliminates the layer first: the quantity equals the same form applied to `z` with composed coefficients, and the program bounds that form by its center and the centered moments of `z`.  [The request](request.txt) states the task, [the reviews](review.md) compare the statements with it, and [the journal](journal.md) records the choices of the proofs.

## The identity and the enclosure

`functional_layer` of [the specification](Spec.lean) states, for every `z` integrable on `[0, 1]` and every real `x`, that the functional with coefficients `k = (D, p, q₀, q₁, q₂)` applied to the layer equals the functional with the coefficients `compose k b w r a c` applied to `z`:

| Coefficient | Value |
|---|---|
| `D'` | `D + b (p + q₀)` |
| `p'` | `p w` |
| `q₀'` | `p r + (w + r) q₀` |
| `q₁'` | `p a + w q₁ + (a q₁ + c q₂)/2` |
| `q₂'` | `−p c + w q₂ + (a q₂ − c q₁)/2` |

The proof expands both kernels by the subtraction formulas, so that the layer is `b + w z(t) + r m₀ + (a C − c S) cos 2πt + (a S + c C) sin 2πt` with the three moments `m₀ = ∫ z`, `C = ∫ cos(2πs) z(s) ds`, and `S = ∫ sin(2πs) z(s) ds` (`layer_eq`).  The outer integral then needs the integrals over `[0, 1]` of `cos 2πt`, `sin 2πt`, their squares, and their product, which `intervalIntegral.integral_comp_mul_left` reduces to Mathlib's `integral_cos`, `integral_sin`, `integral_cos_sq`, `integral_sin_sq`, and `integral_sin_mul_cos₁` (`integral_trig`).  No step uses Fubini's theorem, continuity of `z`, or a quadrature rule.

`functional_bound` states that for `ℓ ≤ z ≤ h` on `[0, 1]` and `x ∈ [0, 1]` the functional lies within `radius ℓ h k = (h − ℓ)/2 (|p| + |q₀| + |q₁| + |q₂|)` of `center ℓ h k = D + (p + q₀)(ℓ + h)/2`.  The point value and the mean of `z` lie within `(h − ℓ)/2` of the midpoint, and each sinusoidal moment of `z` equals the moment of `z − (ℓ + h)/2`, since the sinusoid's integral over a period is 0, so its magnitude is at most `(h − ℓ)/2` (`moment_le`).  `functional_layer_bound` applies the bound to the composed coefficients, and `functional_layer_bound_continuous` states it for the continuous functions of the request.  Since `p' + q₀' = (p + q₀)(w + r)`, the center at the composed coefficients is `D + (p + q₀)(b + (w + r)(ℓ + h)/2)` (`center_compose`).

## The program and its statuses

[The program](Program.lean) takes the twelve binary64 words `zlo zhi b w r a c d p q0 q1 q2` and returns the words `(status, lo, hi)`.  `valid` checks that every word is finite and that `zlo ≤ zhi`.  The interval calculation `core` encloses the composed coefficients, the half-width `ρ = (zhi − zlo)·½` from the difference, which is exact for ends within a factor of two, the center `D + (p + q₀)(b + (w + r)(zlo + ρ))`, and the radius `ρ (|p'| + |q₀'| + |q₁'| + |q₂'|)`, all with the outward-rounded operations of [the interval library](../../Interval/README.md).  It returns the sum of the center and `[−e, e]` for the upper end `e` of the radius.  The sums `p + q₀` and `w + r` are formed before they multiply the offset `zlo + ρ`, so an exact cancellation in either leaves only the outward step `±2^-1074` of an exact zero.

| Status | Meaning | Ends |
|---|---|---|
| 0 | Valid input; the interval is a proved enclosure | Finite, `lo ≤ hi` |
| 1 | Valid input; an operation of `core` rejected, which needs `scale > 2^880` | `+0`, `+0` |
| 3 | A nonfinite word or `zlo > zhi` | `+0`, `+0` |

`directBound`, which the module does not export, is the ordinary interval evaluation of the composition.  It encloses the range of the layer from `[zlo, zhi]` and moments in `[−ρ, ρ]`, then applies the functional to every function in that range, with the point value, the mean, and the two moments of the layer enclosed independently.

## Theorems

`Input.scale` is `(1 + |zlo| + |zhi|)(1 + |b| + |w| + |r| + |a| + |c| + |D| + |p| + |q₀| + |q₁| + |q₂|)²`, and `Input.slack` is `(|D| + |p + q₀|(|b| + |w + r|(|zlo| + |zhi|)) + ρ T)/2^44 + scale/2^1050`, with `T` the sum of the magnitudes of the terms of `p'`, `q₀'`, `q₁'`, and `q₂'` (`Input.terms`).  The first part of the slack is relative to the magnitudes of the center's terms and of the radius's terms.  The second part covers the floor `2^-1074` of an outward step, which later products multiply by the coefficients and the offset: an exact cancellation in `w + r` leaves an interval of width about `2^-1073` that the offset multiplies.

| Theorem | File | Statement |
|---|---|---|
| `functional_layer` | [Spec.lean](Spec.lean) | The substitution identity, for every interval-integrable `z` and every real `x`. |
| `functional_bound`, `functional_layer_bound`, `functional_layer_bound_continuous` | [Spec.lean](Spec.lean) | The centered enclosure of a functional of `z`, and of the functional of the layer, for interval-integrable and for continuous `z` with `ℓ ≤ z ≤ h` on `[0, 1]` and `x ∈ [0, 1]`. |
| `layerFunctional_sound` | [Proof.lean](Proof.lean) | The status is 0, 1, or 3; 3 exactly for an invalid input; 1 exactly for a valid input whose `core` rejects; failure has zero words; success has a valid input, finite ordered ends, the ideal interval `ContainsIdeal`, and the inclusion `EnclosesAll` of `G(z, x)` for every admissible `z` and every `x ∈ [0, 1]`. |
| `layerFunctional_close` | [Width.lean](Width.lean) | For a valid input with `scale ≤ 2^880`: status 0, and each end within `slack` of the ideal interval. |
| `layerFunctional_spec` | [Width.lean](Width.lean) | `LayerSpec x (layerFunctional x)` for every input, which adds that status 1 implies `scale > 2^880`. |
| `layerFunctional_master` | [Master.lean](Master.lean) | `Verified.Master` of the export `layerFunctional` with the room 0, the domain `True`, and the relation `LayerSpec`. |
| `layerFunctional_call`, `layerFunctional_callSpec`, `layerFunctional_bound` | [Master.lean](Master.lean) | Function 31 returns the words of `layerFunctional x` itself from a ready store, with the premise `True`, and the generated allocation bound is 0. |
| `fourierfunctional_interface`, `fourierfunctional_initial`, `fourierfunctional_binary`, `compiled.validity` | [Master.lean](Master.lean), [Compiled.lean](Compiled.lean) | The complete export list, the absent imports, start function, tables, and segments, the memory, the globals' initial values, and the entry's signature; the readiness of the first store; the encoding and decoding of the module, the validity of the module and of its binary. |
| `fourierfunctional_file`, `fourierfunctional_file_decode`, `fourierfunctional_file_valid`, `fourierfunctional_file_master` | [File.lean](File.lean) | `build/verified/fourierfunctional.wasm` holds the encoding, decodes to the module, is a valid binary, and decodes to a valid module with the complete export list whose export satisfies the master statement. |
| `directBound_sound` | [Direct.lean](Direct.lean) | An accepted direct evaluation contains `G(z, x)` for every admissible `z` and `x`. |
| `radius_compose_le` | [Spec.lean](Spec.lean) | For `ℓ ≤ h`, the composed radius is at most the direct method's radius `(h − ℓ)/2 (\|w\| + \|r\| + \|a\| + \|c\|)(\|p\| + \|q₀\| + \|q₁\| + \|q₂\|)`. |
| `mode_check`, `mode_narrow`, `mode_exact`, `mode_enclosure`, `mode_direct_check`, `mode_direct_wide`, `mode_independent_wide`, `layerFunctional_mode` | [Example.lean](Example.lean) | The first kernel case (below). |
| `mix_check`, `mix_narrow`, `mix_exact`, `mix_direct_check`, `mix_direct_wide` | [Example.lean](Example.lean) | The second kernel case (below). |
| `generic_check`, `overflow_status`, `nan_status`, `reversed_status` | [Example.lean](Example.lean) | The words of an input with every word nonzero and a positive radius, and the statuses 1 and 3 of an overflow, a NaN word, and reversed ends, by the kernel's evaluation. |

`#print axioms` reports `propext`, `Classical.choice`, and `Quot.sound` for every theorem of the table.

### What each kind of statement establishes

The mathematical statements are `functional_layer`, the bounds of [the specification](Spec.lean), and `LayerSpec`.  They concern the Lean function `layerFunctional` and the reals, and they say nothing about WebAssembly.  `layerFunctional_master` carries `LayerSpec` to the module: its export named `layerFunctional`, called from a store that `Verified.Ready` states ready on any twelve words, returns without a trap, raises the allocator's `top` by at most 0 bytes, keeps every region of the heap, and returns words that satisfy `LayerSpec`.  The function that the module computes appears in the master statement only under an existential.

`layerFunctional_call` and `layerFunctional_callSpec` are the execution statements.  Function 31, called from a ready store on the representation of `x`, twelve f64 words that the caller passes in the order of the fields, returns the representation of `layerFunctional x` itself, the words `(i64 status, f64 lo, f64 hi)`, bit for bit.  Its premises are a ready store (`Verified.Ready`: the allocator invariant, a memory cap of at most 65,535 pages, and the program's tables, of which there are none), arguments represented in that store, and no moved object; the precondition is `True`, since `compiled.layerFunctional.trapFree` has the bound 0 (`layerFunctional_bound`, from `compiled.layerFunctional.bound_eq`).  The generated `fourierfunctional_initial`, from the generated `compiled.initial`, states that the store in which the module starts is ready: its memory starts at 16 pages, and its four mutable globals hold the allocator's top, 4,096, and three zero words.

`fourierfunctional_interface` states that `Wasm.Encoding.Spec.exports compiled.module` is `exportList`: the functions `alloc` (0), `release` (1), and `layerFunctional` (31), the globals `allocCount` (2) and `freeCount` (3), and the memory `memory` (0).  It also states that the module has no function or other imports, no start function, no tables, and no element or data segments, that its memory has 16 pages at the start, at most 65,535, and 32-bit addresses, that the program has no constant tables, and that function 31 takes twelve f64 values and returns an i64 and two f64 values.  `compiled.validity`, which `Verified.Wasi.Reflect.emitValidity` writes after `verified_compile`, states `Wasm.Encoding.Spec.Validity.Module compiled.module`, and `fourierfunctional_binary` joins the encoding, the decoding, `Wasm.Encoding.Encodes`, `Wasm.Encoding.ValidBinary` of the bytes, and the validity and complete export list of `compiled.module`.  The file theorems connect the written file to these statements through `Wasm.Encoding.encode_valid compiled.module _ compiled.validity fourierfunctional_file`.  No theorem states the behavior of a WebAssembly engine's instantiation; the master and call statements hold in Talos's semantics, as [the trusted base](../../../../docs/trusted-base.md) states.

## The kernel cases

`modeInput` has `[zlo, zhi] = [−1000, 1000]`, the layer `F = z − 2 ∫ cos 2π(t − s) z(s) ds`, which removes the first Fourier mode, and the projection `0.75 ∫ cos 2π(t − x) F + 0.5 ∫ sin 2π(t − x) F`, whose average is zero and whose sine term is nonzero.  Every composed coefficient is exactly 0, and `mode_exact` states that `G(z, x) = 0` for every integrable `z` and every `x`.  The kernel evaluates the export's Lean function (`mode_check`) to an interval within `±2^-31` (`mode_narrow`, `mode_enclosure`), and `layerFunctional_mode` states the same words for the compiled export.  The kernel evaluates the direct method to an interval at least 7,400 wide (`mode_direct_check`, `mode_direct_wide`), which `directBound_sound` makes a valid enclosure.

`mode_independent_wide` states, without any program, that every enclosure built from an interval `[Flo, Fhi]` containing every value of the layer of every continuous `z` between −1000 and 1000, followed by an interval `[Lo, Hi]` bounding the functional of every continuous function with values in `[Flo, Fhi]`, is at least 650 wide.  The constant inputs `z ≡ ±1000` force `[−1000, 1000] ⊆ [Flo, Fhi]`, and the functions `±800 (0.75 cos 2πt + 0.5 sin 2πt)` give the functional ±325.

`mixInput` has `b = 3`, `w = 0`, `r = 1/2`, `a = c = 1`, `D = 1/4`, `p = 1`, `q₀ = −1`, `q₁ = −2`, and `q₂ = 0`, which exercises the terms of the layer's constant and sine, of the point value, and of the mean.  Its composed coefficients but `D' = 1/4` vanish (`mix_exact`), the export's interval lies within `1/4 ± 2^-31` (`mix_narrow`), and the direct method's is at least 18,000 wide (`mix_direct_wide`).

## Tests

| Command | Result |
|---|---|
| `make emit-fourierfunctional file-fourierfunctional` | The module validates with `wasm-tools`; the four file theorems report the three standard axioms. |
| `make cases-fourierfunctional` | 58 cases of [the case generator](../../../../tests/TestSupport/Modules/FourierFunctional.lean) in Wasmtime against native Lean, with zero allocations: 18 accepted, 2 rejected by overflow, 38 invalid. |
| `make native-verified-fourierfunctional` | With CompCert 3.18 for AArch64: 32 of 32 functions translate, the program of `clightgen` matches the translation, and the 58 cases agree in C. |
| `make fourierfunctional` | [The exact check](../../../../tests/fourierfunctional/check.py) on 209 inputs, then five seeded faults. |

The cases cover a projection with zero average, a nonzero sine term in the layer and in the projection, nonconstant inputs, cancellation in `w + r` and in `p + q₀`, the offsets `2^40` and `2^60` with thin and equal ends, signed zeros, subnormal words, the magnitudes `2^290` and `10^300`, an overflowing `zhi − zlo`, reversed ends, ends one step apart in the wrong order, and NaN and both infinities in each of the twelve positions.

The exact check computes, in Python's `fractions`, the quantity from the definitions of `F` and `G` over `Q[1/(2π)]` for `z = s^k` (`k = 0, …, 3`) and `3s² − sin 4πs` at `x ∈ {0, ¼, ½, ¾}`, with the integrals of `t^k cos 2πmt` and `t^k sin 2πmt` by integration by parts and products of sinusoids by the product formulas, and requires it to equal the composed form in all 800 evaluations.  It requires the module's words to equal those of an independent Python model of the program on all 209 inputs, and the status, zero-word, ideal-interval, acceptance, and slack clauses to hold in exact arithmetic.  It requires the exact quantity of `z = zlo`, `zhi`, `zlo + (zhi − zlo)s^k`, and `mid + ρ cos 2πs`, with π enclosed by Machin's formula, to lie in the accepted intervals, 340 of 340.  The first slack expression of the design, `(…)/2^44 + (1 + X + T)/2^1050`, fails on the recorded input `zlo = zhi = 2^30`, `w = 1`, `r = −1`, `p = 1`, where the outward step of `w + r = 0` multiplied by the offset leaves the ends `5.3·10^-315` from the ideal interval against `2.5·10^-316`; the check requires that failure and the slack of [the statements](Claims.lean) at the same input.  With `--fault`, the check replaces its own composed coefficients by a wrong formula, ½ replaced by 1, `+p c`, `c q₁ − a q₂`, `q₁` and `q₂` exchanged, or `D' = D + b p`, and the target requires both the identity check and the program check to fail for each.

### Widths against the direct evaluation and the exact range

In exact arithmetic the direct method has the same center and the radius `R_D = ρ (|w| + |r| + |a| + |c|)(|p| + |q₀| + |q₁| + |q₂|)`.  Each term of the expansion of the composed radius `R_P = ρ (|p'| + |q₀'| + |q₁'| + |q₂'|)` by the triangle inequality occurs in the expansion of `R_D` with a coefficient at least as large, so `R_P ≤ R_D`.  The terms `q₀ a`, `q₀ c`, `q₁ r`, and `q₂ r`, which orthogonality removes, and the halves of the cross terms account for the difference, together with cancellation in the composed coefficients.  The radii are equal, for example, when the functional is the point evaluation alone (`D = 0`, `p = 1`, `q = 0`) for any layer.  `radius_compose_le` states `R_P ≤ R_D`.

The half-width of the exact range of `G` over continuous `z` is `ρ (|p'| + ∫₀¹ |q₀' + q₁' cos 2πu + q₂' sin 2πu| du)`, which near-extremal continuous functions approach.  The radius `R_P` bounds each moment separately; since the mean of `|α + R cos θ|` is at least `|α|` and at least `2R/π`, and `|q₁'| + |q₂'| ≤ √2 R` for `R = √(q₁'² + q₂'²)`, an argument on paper gives `R_P ≤ (1 + π/√2)` times that half-width.  The family states neither the exact range nor this factor as a theorem.  The check reports the measured ratio of the export's width to the exact range, with the range evaluated in floating point for the report:

| Input | Export | Direct | `2 R_P` | `2 R_D` | Exact range | Export / range |
|---|---|---|---|---|---|---|
| `mode` | 2.0e-12 | 7.5e3 | 0 | 7.5e3 | 0 | |
| `mix` | 4.1e-12 | 2.0e4 | 0 | 2.0e4 | 0 | |
| `generic` | 13.05 | 23.93 | 13.05 | 23.93 | 7.42 | 1.76 |
| `zeroavg` | 10.0 | 42.5 | 10.0 | 42.5 | 4.64 | 2.16 |
| `sineonly` | 0.75 | 1.5 | 0.75 | 1.5 | 0.477 | 1.57 |
| `constmode` | 3.3e-15 | 2.75 | 0 | 2.75 | 0 | |
| `pointmean` | 2.0 | 2.0 | 2.0 | 2.0 | 2.0 | 1.00 |
| `offset60` | 4.9e-15 | 1.9e3 | 0 | 704 | 0 | |
| `offset60pm` | 512 | 4.7e3 | 512 | 512 | 512 | 1.00 |
| `large` | 8.0e198 | 1.6e199 | 8.0e198 | 1.6e199 | 5.1e198 | 1.57 |

The export's result is informative when the composed radius and the slack are small against the decision that uses it.  Rounding at the offset dominates when `|p + q₀||w + r|(|zlo| + |zhi|)` is large without cancellation, as `offset40` shows with a width of `3.9·10^-3` around a center near `1.4·10^12`.  The direct result is as informative as the export's when its radius equals the composed one and its rounding at the offset is small.  It loses when the layer and the projection cancel (`mode`, `mix`, `constmode`), and when the products `w·[zlo, zhi]` and `r·[zlo, zhi]` round at a large offset (`offset60`, `offset60pm`).

## Limitations

The program bounds the four moments separately, so its interval can exceed the exact range: the measured ratio reaches 2.16 on the check's inputs, and no theorem bounds it.  Acceptance and the slack hold on the range `scale ≤ 2^880`; beyond it the program may reject a valid input with status 1, which `LayerSpec` permits.  The slack's constants `2^-44` and `2^-1050` come from the proof's step budgets, and the check measures the largest ratio of an end's distance from the ideal interval to the slack at 0.035 on its inputs.  `directBound` is proved sound but has no width theorem; its widths in the kernel cases come from the kernel's evaluation.  The statements hold in Talos's semantics and Lean's model of Clight; the WebAssembly engines and CompCert's executable are trusted as [the trusted base](../../../../docs/trusted-base.md) states.

## Composing the program and its theorems

A later development that needs the enclosure of a special case uses the real theorems of [the specification](Spec.lean), which import only Mathlib: `functional_layer` rewrites a functional of the layer to the composed form, and `functional_bound` encloses any functional of the form `D + p g(x) + ∫ (q₀ + q₁ cos + q₂ sin)(2π(t − x)) g(t) dt` of an integrable `g` between two bounds.  A program that calls the compiled export from another verified module uses `layerFunctional_call` for the exact words, or `layerFunctional_master` with `Verified.Master.mono` to narrow the domain or weaken `LayerSpec`.  A host that loads `build/verified/fourierfunctional.wasm` relies on `fourierfunctional_file_master`, which identifies the file's module, and calls the export with the twelve words in the order `zlo zhi b w r a c d p q0 q1 q2`.  A Lean program that composes `layerFunctional` as a definition lists the interval operations and the family's functions before its own in `verified_compile`, as [the compilation](Compiled.lean) does, and uses `layerFunctional_spec` for the Lean function.

## References

- [The interval library](../../Interval/README.md) and [its widths](../../Integration/Fourier/README.md#theorems), whose `mul_width` the width lemmas of [Fit.lean](Fit.lean) use.
- [The validated Fourier coefficients](../../Integration/Fourier/README.md), the template of the statuses, the master statement, and the exact check.
- [The verified compiler manual](../../../../docs/verified-manual.md).
