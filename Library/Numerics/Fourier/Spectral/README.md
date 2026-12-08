# A certified finite spectral sum and its derivatives

This directory encloses a finite Fourier sum with multipliers and its first two derivatives at every point of a cell, as interval jets.  It takes intervals of the Fourier coefficients as input, such as those of [the validated Fourier coefficients](../../Integration/Fourier/README.md), and states their containment of the true coefficients as a premise.

## Problem and scope

The integral of a function against a periodic kernel of the difference of its arguments multiplies each Fourier coefficient of the function by a multiplier, and a kernel with finitely many Fourier modes gives a finite sum.  Samples at grid nodes do not determine the output: with the multipliers `R_0 = 1` and `R_(±1) = 1/2` acting on the Fourier coefficients of the input, a perturbation `(ε/2)(1 − cos(2πNx))` that vanishes at the grid nodes `j/N` still shifts the output by `ε/2`, a counterexample that the evidence below checks.  The first and second derivatives of the output follow from the same coefficients.  For coefficients `ζ_k`, the output is the finite sum

`S(x) = Σ_{|k| ≤ K} R_k ζ_k e^(2πikx/L)`,

and its `m`-th derivative has the factor `(2πik/L)^m` in the term of mode `k`.  The certified object is that sum and its first two derivatives on a cell `[a, b]`: for intervals that contain the real and imaginary parts of each `ζ_k`, the program returns intervals that contain the real and imaginary parts of `S`, `S'`, and `S''` at every real point of the cell.  The finite sum is the model, so no Fourier tail enters; an infinite operator would need a separate tail theorem.  The differentiability of `S` is that of a finite trigonometric sum and requires nothing of the input function `z`, whose coefficients enter only through the premise on their intervals.

The family is in `Library/Numerics/Fourier/Spectral`, namespace `Library.Numerics.Fourier.Spectral`, registered module `spectral`, beside [the discrete transform](../README.md) and [the radix-2 transform](../Fft/README.md).  It uses [the interval library](../../Interval/README.md) for the arithmetic, its `sinI`, `cosI`, and `piI`, and [the interval jets](../../Interval/Jets/README.md) for the result and its relation `JetOn`.  No FFT enters.

## Specification and algorithm

[The specification](Spec.lean) defines the coefficient `zhat L hL z k` as Mathlib's `fourierCoeffOn` of `z` on `[0, L]`, which `zhat_eq` writes as `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`, and `spectralSum L K R ζ m x` as `Σ_{|k| ≤ K} R_k ζ_k (2πik/L)^m e^(2πikx/L)`.  `hasDerivAt_spectralSum` proves `S_m' = S_(m+1)` for every `m`, and `iteratedDeriv_spectralSum` that the `m`-th derivative of `S_0` is `S_m`, so the factor `(2πik/L)^m` is the exact derivative of the finite sum and not an assumption.  The semantics stays complex: the program returns one interval jet for `Re S` and one for `Im S`.  When `R_(-k) = conj R_k` and `ζ_(-k) = conj ζ_k`, as for a real input function and a real operator, `spectralSum_im_eq_zero` proves `Im S_m = 0`, so the real jet holds the whole real-valued output.

The input is a float `L`, a cell `[a, b]` of floats, and six arrays of one odd length `n = 2K + 1`: the real and imaginary parts `rre` and `rim` of the multipliers, and the ends `zrl`, `zrh`, `zil`, and `zih` of the coefficient intervals, the entry at index `j` for the mode `k = j − K` (`mult`, `CoeffIn`).  `ValidSpectral` requires `L` finite and above 0, `a` and `b` finite with `a ≤ b`, the six lengths equal and odd, finite multipliers, and coefficient intervals with finite ends in order.

[The program](Program.lean) checks the input with `validSpectral` and returns `invalidJet` in both jets, status 3 in every interval, for invalid input.  Otherwise it starts from the point 0 in every interval and adds the modes in the order of their indices (`modeStep`).  For mode `k` it computes `ω_k = 2πk/L` as `(piI + piI)(j − K)/L` with outward rounding, the angle `ω_k x` on the cell as the interval product of `ω_k` and `[a, b]`, its cosine and sine with `cosI` and `sinI`, and `R_k ζ_k = p + iq` from the point intervals of the multiplier and the coefficient intervals.  The term's real and imaginary parts are `u = p cos − q sin` and `v = p sin + q cos`.  The factor `iω` maps `(u, v)` to `(−ωv, ωu)` and `(iω)² = −ω²` maps it to `(−ω²u, −ω²v)` (`mode_parts`), so the real jet gains `u`, `−ωv`, and `−ω²u`, and the imaginary jet `v`, `ωu`, and `−ω²v`, with `ω²` from the interval square.  Each interval has status 0, or 1 when the interval library rejects a step, as after an overflow or a division by a period so small that `ω` overflows, and a rejected interval stays rejected through the later sums.  The call allocates nothing (`compiled.spectralJet.bound_eq` states the bound 0), and its cost is linear in the number of modes.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `spectralJet_master` | [`Master.lean`](Master.lean) | The export `spectralJet`, called on any arguments, returns without a trap a result that `SpectralJetSpec` describes. |
| `SpectralJetSpec` | [`Spec.lean`](Spec.lean) | Status 3 in every interval of both jets exactly for invalid input, status 0 or 1 otherwise, and valid input for every accepted interval; for every `ζ` in the coefficient intervals and every real `x` of the cell, the intervals `val`, `d1`, and `d2` of the real jet, when accepted, contain `Re S_0(x)`, `Re S_1(x)`, and `Re S_2(x)`, respectively, and those of the imaginary jet the imaginary parts; the real jet, when accepted, encloses `Re S_0` on the cell (`JetOn`), and the imaginary jet `Im S_0`. |
| `spectralJet_spec` | [`Proof.lean`](Proof.lean) | `SpectralJetSpec` for the Lean function, for arrays of at most `2^53` elements. |
| `spectralJet_sound` | [`Proof.lean`](Proof.lean) | For `L > 0` and any `z : ℝ → ℂ` whose coefficients `zhat L hL z k`, `|k| ≤ K`, lie in the coefficient intervals: at every real point of the cell, each accepted interval contains its part of `S_m(x) = Σ R_k zhat_k (2πik/L)^m e^(2πikx/L)`, the real or imaginary part with `m = 0, 1, 2` for `val`, `d1`, and `d2`, and the real jet, when accepted, encloses `Re S_0` on the cell, and the imaginary jet `Im S_0`. |
| `hasDerivAt_spectralSum`, `iteratedDeriv_spectralSum` | [`RealProof.lean`](RealProof.lean) | `S_m' = S_(m+1)`, and the `m`-th derivative of `S_0` is `S_m`, for every `L`, `K`, `R`, and `ζ`. |
| `hasDerivAt_re`, `hasDerivAt_im`, `jetOn_re`, `jetOn_im` | [`RealProof.lean`](RealProof.lean) | The parts of `S_m` have the parts of `S_(m+1)` as derivatives, and intervals that contain the parts of `S_0`, `S_1`, and `S_2` on a cell form a jet that encloses the part of `S_0` there. |
| `spectralSum_im_eq_zero` | [`RealProof.lean`](RealProof.lean) | Under `R_(-k) = conj R_k` and `ζ_(-k) = conj ζ_k` for the modes `\|k\| ≤ K`, `Im S_m(x) = 0`. |
| `zhat_eq` | [`RealProof.lean`](RealProof.lean) | `fourierCoeffOn` on `[0, L]` is `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`. |
| `mode_parts`, `sum_modes`, `spectralSum_parts` | [`RealProof.lean`](RealProof.lean) | One term in cosines and sines with the maps of `iω` and `(iω)²`, and the modes indexed by array positions. |
| `validSpectral_iff`, `modeStep_encloses`, `modeLoop_encloses` | [`Proof.lean`](Proof.lean) | The input check as `ValidSpectral`, one mode's step, and the loop invariant: after the modes `j < J`, each interval encloses its partial sum. |
| `cosExample_accepted`, `cosExample_jetOn` | [`Example.lean`](Example.lean) | For `cos(2πx)`, `L = 1`, the modes `0, ±1`, and the cell `[0, 1/8]`, every interval is accepted, by the kernel's evaluation, and the real jet encloses `cos(2πx)`, `−2π sin(2πx)`, and `−4π² cos(2πx)` on the cell. |
| `spectral_file`, `spectral_file_decode` | [`File.lean`](File.lean) | `build/verified/spectral.wasm` holds the encoding of `compiled.module` and decodes to the module of `compiled.bytes`. |

`#print axioms` of each theorem of the table reports only `propext`, `Classical.choice`, and `Quot.sound`.  An array in the module's memory has fewer than `2^29` elements, so the master theorem has no size hypothesis, and the size premise `2^53` of `spectralJet_spec` makes each mode index exact as a float.  The theorems state soundness and no acceptance: a program that rejected every input would satisfy them, and `spectralJet_master` alone admits an export that never accepts.  The generated `compiled.spectralJet.implements` identifies the export with the Lean function `spectralJet`, of which `cosExample_accepted` proves one accepted case with the premises of the soundness theorem satisfied, and the check below finds every input of moderate magnitude accepted, but no theorem states which inputs the program accepts.  `cosExample_jetOn` instantiates `spectralJet_spec` with the coefficients of `cos(2πx)` given as numbers, and no theorem computes them as `zhat`.

The proof separates the calculus from the arithmetic.  The calculus of [`RealProof.lean`](RealProof.lean) differentiates the finite sum with Mathlib's `HasDerivAt.cexp`, `HasDerivAt.fun_sum`, and `Complex.reCLM` and `Complex.imCLM`, and writes each term in cosines and sines with `Complex.exp_mul_I`.  `zhat_eq` uses Mathlib's `fourierCoeffOn_eq_integral` and `fourier_coe_apply`.  [`Proof.lean`](Proof.lean) proves the input check equivalent to `ValidSpectral` with the interval library's `finite_iff`, `le_iff_value`, and `lt_iff_value` and the dialect's `loop_and_iff`, and proves the loop's invariant with `loop_induction`: one mode's step composes `encloses_add`, `encloses_sub`, `encloses_mul`, `encloses_div`, `encloses_sq`, `encloses_pi`, `encloses_cosI`, and `encloses_sinI`, with `toFloat_exact` for the mode index, and the identities of `mode_parts` match the program's intervals to the terms with their factors.

## Evidence

The commands below ran on an AArch64 Linux host with Lean v4.36.0 and Wasmtime 44.

| Command | Result |
|---|---|
| `lake -K leanThreads=1 build Library.Masters Library Library.Native verified-cases-spectral` | Built, no errors or warnings in this directory; the registry accepts `spectralJet_master`. |
| `make file-spectral` | `spectral_file` and `spectral_file_decode` hold, with the three axioms. |
| `make cases-spectral` | 23 cases of [the case generator](../../../../tests/TestSupport/Modules/Spectral.lean) agree with native Lean in Wasmtime, with the host's six arrays the only live blocks after each call. |
| `make native-verified-spectral` with CompCert 3.18 for AArch64 | The module translated to C, clightgen's reading equal to the translation, and the 23 cases agree. |
| `make baremetal-verified-spectral` | The 23 cases agree on QEMU's AArch64 virt machine without an operating system. |
| `make spectral` | 9,584 containments of exact enclosures at sample points and coefficients of 68 accepted inputs, none undecided; 12 invalid inputs with status 3 in every interval; 2 overflowing inputs with statuses 0 or 1; the counterexample's enclosures separated; the three seeded faults detected. |

The cases cover `cos(2πx)` on cells of `[0, 1]` and across 0, a zero-width cell, a constant with `K = 0`, complex multipliers and coefficient intervals of nonzero width with `K` up to 3, a period of `2π`, signed zeros and subnormal values, and coefficients of `10^300` and a period of `10^-300`, whose sums overflow.  The invalid inputs are a period of 0, below 0, or NaN, a reversed or infinite cell, an even length, no modes, arrays of unequal lengths, a NaN multiplier, an infinite coefficient end, and a reversed coefficient interval.  [The family's check](../../../../tests/spectral/check.py) computes, with Python's integers and fractions, an enclosure of each part of `S_0`, `S_1`, and `S_2` at six points of each cell, the ends included, for four choices of the coefficients in their intervals: π between partial sums of Machin's formula, and the cosine and sine of `2πr` for the exact rational turn `r = kx/L` between partial sums of Taylor's series after reduction to `[0, π/4]`.  It fails unless every accepted interval contains the enclosure.  Its corpus adds 60 random inputs with `K` up to 8, and the seeded faults, an accepted value interval narrowed from below, status 0 reported for invalid input, and a negated first derivative, gave 117, 12, and 748 violations.

The counterexample, with the multipliers `R_0 = 1` and `R_(±1) = 1/2` among the modes `|k| ≤ 8`, `a(x) = sin(2πx)`, and the perturbation `r` with `ε = 0.2` and `N = 8`, gives on the cell `[0, 1/64]` at the grid node 0, where the two inputs agree, the value enclosures `[−0.0000, 0.0491]` for `G(a)` and `[0.1000, 0.1491]` for `G(a + r)`: the exact ranges are `[0, 0.0490]` and `[0.1, 0.1490]`, so the cell's enclosures separate the outputs that grid samples of the input cannot distinguish.

The width of each interval shrinks linearly with the cell width `h`, because `cosI` and `sinI` enclose the cosine and sine of an angle interval by a Lipschitz bound around its midpoint.  For `cos(2πx)` on `[0, h]`, where the exact ranges shrink quadratically near the maximum:

| `h` | value width | exact range | `S''` width | exact `S''` range |
|---|---|---|---|---|
| `2^-3` | 0.469 | 0.293 | 18.5 | 11.6 |
| `2^-6` | 0.0503 | 0.00482 | 1.99 | 0.190 |
| `2^-9` | 0.00616 | 7.53e-5 | 0.243 | 0.00297 |
| `2^-12` | 7.67e-4 | 1.18e-6 | 0.0303 | 4.65e-5 |

With coefficients `2^-|k|` on `[0, 1/64]`, the widths grow with the number of modes, those of the first and second derivatives faster through the factors `ω` and `ω²`, and converge as the coefficients decay:

| `K` | value width | `S'` width | `S''` width |
|---|---|---|---|
| 1 | 0.0503 | 0.617 | 1.99 |
| 4 | 0.168 | 4.47 | 41.2 |
| 16 | 0.211 | 7.38 | 114 |
| 32 | 0.211 | 7.38 | 115 |

The time per call in the host's bench mode grows linearly with the modes: 7.6 µs for `K = 1`, 74 µs for `K = 16`, and 1.15 ms for `K = 256`, about 2.2 µs per mode.

## Limits and follow-on

The theorems state soundness only.  An acceptance theorem, which would state that valid input of moderate magnitude gives accepted intervals as the interval jets do, needs acceptance lemmas for the interval library's division by the point `L` and for `lipschitz`, which `sinI` and `cosI` use.  The validated Fourier coefficients prove such lemmas, `div_point_bounded`, `lipschitz_accepts`, `cosI_bounded`, and `sinI_bounded`, and this family does not use them.  The enclosures are first-order in the cell width, so on small cells near an extremum they overestimate the range by a factor that grows like `1/h`.  A centered form that uses the derivative intervals that the program already computes would tighten them to second order.  Each mode's cosine and sine are enclosed separately and the terms added as intervals, so cancellation between modes is not exploited.  The coefficient intervals are premises, and the validated Fourier coefficients compute them; for the true coefficients of a function, `spectralJet_sound` requires their containment and nothing about the function's integrability.  The cell may lie anywhere on the real line, since the finite sum is defined and `L`-periodic everywhere.  A composition of the real jet with the interval jets' affine maps and `jetTanh` needs conjugate-symmetric multipliers and coefficient intervals, under which `spectralSum_im_eq_zero` proves that the imaginary part vanishes, and the identification of the validated coefficients with `zhat`, Mathlib's `fourierCoeffOn`.  The validated coefficients' `coeff_eq_fourierCoeffOn` states that identification for a real function.  For represented multipliers, the symmetry premise of `spectralSum_im_eq_zero` concerns `mult` at the modes `|k| ≤ K` only, which equal values at mirrored array positions provide.

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Section 1 (the example of the introduction)](https://arxiv.org/abs/2611.09038v1)
- [Discrete Fourier transform](../README.md)
- [Verified second-order interval jets, with a certified tanh](../../Interval/Jets/README.md)
