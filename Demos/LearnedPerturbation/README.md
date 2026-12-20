# A perturbation bound of the continuous learned Poisson operator

## Problem and scope

[The learned Poisson checker](../../Library/Numerics/Poisson/Learned/README.md) bounds the error of a trained Fourier neural operator for one forcing.  This directory proves how much the operator's output can change when its input changes.  `V P f` is output channel 0 of [the network family's](../../Library/Numerics/Fourier/Fno/README.md) exact continuum model `netMap` after its seven layers, with the kinds, widths, and modes of `Learned.prediction`, the period 1, the words of `P` read as exact reals by `par`, and the input `f` in every input channel, so that `prediction P = V P forcing` (`prediction_eq`).  The layers are an affine lift to 8 channels, tanh, an affine map to 4 channels, the Fourier layer with the modes `−16, …, 16`, an affine map to 8 channels, tanh, and a projection to one channel.

`perturbation` states, for every array `P` of binary64 words, every pair of inputs `f` and `g` continuous on `[0, 1]` with `|f(t) − g(t)| ≤ D` there, and every point `x` of `[0, 1]`, that `|V P f x − V P g x| ≤ D/4 Σ_{j ≤ 8} Σ_{i ≤ 8} (|A j i| + H j i)` for any `H` with `H j i ≥ 0` and `Σ_{m < 33} ‖B j i m‖² ≤ (H j i)²`.  The inputs need no periodicity, no derivative, and no equality of their values at the ends, and their values outside `[0, 1]` are arbitrary.  `D ≥ 0` follows from the hypothesis at `t = 0`.  The theorem involves no program, no call, and no sampling: it concerns the exact model.

## The coefficients

With `p n = par P n`, the path from lifted channel `i < 8` to row `j < 8` has the signed coefficient `a j i = p(1168 + j) p(i) Σ_{c < 4} Σ_{d < 4} p(1128 + 4j + c) p(52 + 4c + d) p(16 + 8d + i)` through the pointwise part of the Fourier layer, and the complex coefficient `b j i m`, the same formula with `p(52 + 4c + d)` replaced by `p(72 + 33(4c + d) + m) + I p(600 + 33(4c + d) + m)`, through the multiplier of mode index `m`.  `coeff` integrates against `e^(−2πiks)`, Mathlib's `fourierCoeffOn`, and `spectralSum` sums against `e^(+2πikx)`, with the multiplier of frequency `k` at index `k + 16`, so mode index `m` has frequency `m − 16` (`mult_eq_multAt`, `b_eq_multAt`).  `A` and `B` extend `a` and `b` with `select`: row 8 is the signed sum of the rows `j < 8`, column 8 the signed sum of the columns `i < 8`, and entry `(8, 8)` the sum of all 64 entries.  In factored form, with `row j c = select j (t ↦ p(1168 + t) p(1128 + 4t + c))`, `col i d = select i (t ↦ p(t) p(16 + 8d + t))`, and `term j i o step = Σ_c Σ_d row j c · p(o + step (4c + d)) · col i d`, `A j i = term j i 52 1`, `Re B j i m = term j i (72 + m) 33`, and `Im B j i m = term j i (600 + m) 33` for all `j`, `i`, and `m`.

## The proof

tanh is nondecreasing and 1-Lipschitz, so `2 (tanh u − tanh v) = (u − v) + η` with `|η| ≤ |u − v|` (`tanh_sub`).  In the first layer this writes twice the change of lifted channel `i` as `p(i) (h + e_i)`, with `h = f − g` and a remainder `e_i` that is continuous on `[0, 1]`, 0 for `p(i) = 0`, and at most `|h|` in magnitude.  Between the two tanh layers every map is linear and the biases cancel, and at the Fourier layer `coeff` is linear on the channels because they are integrable on `[0, 1]`.  The composed maps from the lifted channels to row `j` are `opC (a j i) (b j i)`, the value of the function times `a j i` plus the real part of the spectral sum of its coefficients with the multipliers `b j i`.  Row `j ≤ 8` of the weighted changes is `opC (A j 8) (B j 8) h + Σ_{i < 8} opC (A j i) (B j i) e_i` (`row_eq`), whose terms are bounded by `opC_le`, `|opC α β φ (x)| ≤ (|α| + H) D` for `|φ| ≤ D` on `[0, 1]` and `x` in `[0, 1]`.  The spectral part of `opC_le` follows from the triangle inequality, the Cauchy–Schwarz inequality over the 33 modes, and Bessel's inequality `Σ_{|k| ≤ 16} ‖φ̂_k‖² ≤ ∫₀¹ φ² ≤ D²`, which `sum_norm_coeff_sq_le` takes on `[0, L]` from Mathlib's Parseval identity `hasSum_sq_fourierCoeffOn` for functions square integrable on `(0, L]`.  At the output the tanh step makes `4 |V f − V g|` at most the joint row's magnitude plus the magnitudes of the rows `j < 8`, which gives the factor 1/4 and the nine rows.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `perturbation` | [`Proof.lean`](Proof.lean) | The bound with `A`, `B`, and any admissible `H`. |
| `perturbation_term`, `perturbation_le` | [`Interface.lean`](Interface.lean) | The bound with every coefficient as `term`: the hypothesis `Σ_{m < 33} (term j i (72 + m) 33² + term j i (600 + m) 33²) ≤ (H j i)²` with `H j i ≥ 0` for `j, i < 9`, and the conclusion `D/4 Σ Σ (\|term j i 52 1\| + H j i)`, or `K D` when the double sum is at most `4 K`. |
| `perturbation_sqrt` | [`Interface.lean`](Interface.lean) | The bound with the least admissible `H j i = √(Σ_m ‖B j i m‖²)`, for every `P`. |
| `A_eq_term`, `B_re`, `B_im`, `norm_B_sq` | [`Interface.lean`](Interface.lean) | The factored forms, and `‖B j i m‖² = Re² + Im²`. |
| `sum_norm_coeff_sq_le`, `sum_norm_coeff_sq_le_sq` | [`Fourier.lean`](Fourier.lean) | Bessel's inequality on `[0, L]` for `L > 0`, for square-integrable functions and for integrable functions bounded by `D`. |
| `spectral_re_le` | [`Fourier.lean`](Fourier.lean) | The real part of `Σ_{\|k\| ≤ K} β_(k+K) φ̂_k e^(2πikx/L)` is at most `H D` at every real `x` when `Σ_{m < 2K+1} ‖β_m‖² ≤ H²` and `\|φ\| ≤ D` on `[0, L]`. |
| `tanh_sub`, `two_mul_tanh_sub_eq`, `abs_rem_le`, `continuousOn_rem` | [`Tanh.lean`](Tanh.lean) | The tanh step and the first layer's remainder. |
| `V_eq`, `mult_eq_multAt` | [`Network.lean`](Network.lean) | `V P f x` written through the layers for every `f`, and the multipliers that `spectralMap` reads. |

`#print axioms` at the ends of [`Example.lean`](Example.lean) and [`Phase.lean`](Phase.lean) reports `propext`, `Classical.choice`, and `Quot.sound` for every theorem of this table and of the tests.

## Tests

| Test | Statement |
|---|---|
| `prediction_eq` | `Learned.prediction P = V P Learned.forcing`, by `rfl`. |
| `A_entry`, `A_joint_row`, `A_joint_col`, `A_corner`, and the same for `B` | The entries `j, i < 8` are `a` and `b`; row 8 and column 8 are the signed sums of the other rows and columns; entry `(8, 8)` is the sum of all 64 coefficients. |
| `b_eq_multAt` | `b` with the multipliers that `multAt` reads at frequency `m − 16`. |
| `continuousOn_edge`, `not_continuousAt_edge`, `edge_ends`, `edge_perturbation` | `edge t = t` for `t ≤ 1` and 0 above is continuous on `[0, 1]`, is not continuous at 1, and differs at the ends; the bound holds for it against the zero input. |
| `V_sharp`, `sharpH_sq`, `sharpH_admissible`, `sharp_sum` | On the array `sharpP` of one path, through both the pointwise weight `p(52)` and the multiplier `p(88)` of frequency 0, the constant input `δ` gives `tanh (2 tanh δ)`, the least admissible `H` is 1 at `(0, 0)`, `(0, 8)`, `(8, 0)`, and `(8, 8)` and 0 elsewhere, and the double sum is 8. |
| `factor_sharp` | For every `r < 1/4`, the estimate with `r` in place of `1/4` is false. |
| `joint_row_needed`, `joint_col_needed` | The estimate without row 8, or without column 8, is false. |
| `shared_V`, `shared_A`, `shared_unsigned`, `shared_B` | On `sharedP`, two rows with the same path and the projection weights 1 and −1, the operator is 0 for every input, the joint row's entries are 0 while the unsigned sum of the rows' entries is 2, and every multiplier is 0. |
| `tanh_harm`, `continuous_harm`, `coeff_half_cos` | The continuous input `harm t = artanh (cos(2πt)/2)` becomes `cos(2πt)/2` after the first tanh, whose coefficients are 1/4 at the frequencies 1 and −1 and 0 elsewhere. |
| `V_path`, `V_harm_B`, `B_path`, `term_path` | On an array of one path with any multipliers, `V P harm x = tanh (((p(89) + p(87)) cos 2πx − (p(617) − p(615)) sin 2πx)/4)`, where `p(89)` and `p(617)` are the real and imaginary parts of the multiplier at frequency 1 and `p(87)` and `p(615)` those at frequency −1; the same in terms of `B P 0 0 17` and `B P 0 0 15`, which are `p(72 + m) + I p(600 + m)` there. |
| `B_phase`, `term_phase`, `V_phase`, `V_phase_quarter` | On `phaseP`, with the imaginary multiplier −1 at frequency 1, `B P 0 0 17 = −I`, the interface's term at `600 + 17` is −1, `V phaseP harm x = tanh (sin(2πx)/4)`, and the value at `x = 1/4` is `tanh (1/4) > 0`. |
| `V_mirror_quarter`, `V_swap_quarter`, `V_flip_quarter`, `phase_separates`, `B_pathW`, `B_altered` | The same word at frequency −1, in the real part, or with the opposite sign gives `−tanh (1/4)`, 0, and `−tanh (1/4)` at `x = 1/4`, and the coefficients `B` of these arrays are `−I` at mode index 15, −1, and `I` at mode index 17. |

The sharpness theorems concern the estimate as a function of the coefficients over all arrays: no factor below 1/4 holds for every array, and the joint row and column are each necessary.  They say nothing about a particular array, whose largest change of the output over admissible inputs can lie far below the bound.  No theorem of this directory bounds that change from below for any array other than `sharpP`.  The coefficients of a real input satisfy `ζ₋ₖ = conj ζₖ`, so the operator depends on the multipliers at the frequencies 1 and −1 only through `R₁ + conj R₋₁` (`V_path`): for every real input, a reversal of the frequencies and a conjugation of the multiplier give the same output, which no test of `V` can tell apart, while `B_altered` distinguishes them in the coefficients.  The input `harm` is even, so the phase tests do not check the sign of the exponent in `coeff`.

## Composition

A numerical proof for a fixed array applies `perturbation_le` with its own `H` and `K`.  It proves `0 ≤ H j i`, the inequality of the squared `term`s for `j, i < 9`, and the bound of the double sum by `4 K`.  `par P n` is `scaledValue (P[n]!.toBits) / 2^1074` by the definition of `CodeLib.IEEE64.value`, and `LeanExe.ProofKit.F64Bits.toBits_ofBits` returns the word of `Float.ofBits w` for every `w` that is not a NaN, so each `term` is a sum of products of five integers over `2^5370`.  The modules import `Demos.LearnedPerturbation` modules, the library, Mathlib, and `LeanExe.ProofKit.F64Bits` (`Example.lean`).  The namespace `LearnedPerturbation` does not depend on the directory, so a copy of the modules under another root changes only the module names of these imports.

## Evidence

The commands below ran on an AArch64 Linux host with Lean v4.36.0 and two Lean threads.

| Command | Result |
|---|---|
| `lake -R -K leanThreads=2 build Demos.LearnedPerturbation.Phase Demos` | The eight modules and the `Demos` root build without warnings; `Example.lean` takes 6 to 12 s, the others at most 4 s each. |
| `make replay-modules REPLAY_MODULES="…"` with the eight modules | LeanChecker replays every module, in 19 s at a peak of 4.9 GB. |
| `make axioms-modules AUDIT_MODULES=Demos.LearnedPerturbation.Phase` | The walk reaches 36,676 declarations of the repository and finds only `propext`, `Classical.choice`, and `Quot.sound`, in 11 s at 6.8 GB. |
| `make layout doc-links` | Both pass. |

## Limits

The theorem gives an upper bound of the change of the exact continuum model, not of a discrete network that samples its input or computes its coefficients by a discrete Fourier transform.  The inputs must be continuous on `[0, 1]`; the proof uses only their integrability there and the integrability of the lifted channels, which a theorem for integrable inputs would need to derive from measurability.  The spectral term uses the full magnitude of each complex coefficient and no conjugate symmetry of the multipliers, since the model takes the real part of each channel's spectral sum.

## Files

| File | Contents |
|---|---|
| [`Spec.lean`](Spec.lean) | `V`, `select`, `a`, `b`, `A`, `B`, `row`, `col`, and `term`. |
| [`Fourier.lean`](Fourier.lean) | Linearity of `coeff`, Bessel's inequality, and the spectral bound. |
| [`Tanh.lean`](Tanh.lean) | The tanh step and the first layer's remainder. |
| [`Network.lean`](Network.lean) | The layers of `V` for every input. |
| [`Proof.lean`](Proof.lean) | `opC`, the path identity, the rows, and `perturbation`. |
| [`Interface.lean`](Interface.lean) | The factored forms and the corollaries. |
| [`Example.lean`](Example.lean) | The tests of the factor, the rows, and the inputs, and the axiom report. |
| [`Phase.lean`](Phase.lean) | The test of an imaginary multiplier at a nonzero frequency, and its axiom report. |
| [`journal.md`](journal.md) | The record of the development. |
