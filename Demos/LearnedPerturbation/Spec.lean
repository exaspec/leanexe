module

public import Library.Numerics.Poisson.Learned.Spec

@[expose] public section

/-!
The definitions of the perturbation theorem for the learned Poisson operator.  `V P f` is output
channel 0 of the network family's exact continuum model `netMap` after its seven layers, with the
kinds, widths, and modes of `Library.Numerics.Poisson.Learned.prediction`, the period 1, the words
of `P` read as exact reals by `par`, and the input `f` in every input channel, so that
`prediction P = V P forcing`.  The layers are an affine lift to 8 channels, tanh, an affine map to
4 channels, the Fourier layer with the modes `-16, …, 16`, an affine map to 8 channels, tanh, and a
projection to one channel.

`a P j i` is the signed coefficient of the path from lifted channel `i` to channel `j` of the second
tanh layer through the pointwise part of the Fourier layer, multiplied by the lift's weight `p(i)` and
the projection's weight `p(1168 + j)`.  `b P j i m` is the complex coefficient of the same path
through the multiplier of mode index `m`, whose frequency is `m - 16`.  `A` and `B` extend both to
`j, i ≤ 8` with `select`: row 8 is the signed sum of the rows `j < 8`, column 8 the signed sum of
the columns `i < 8`, and entry `(8, 8)` the sum of all 64 entries.  `row`, `col`, and `term` give the
same numbers in factored form: `A P j i = term P j i 52 1`, and the real and imaginary parts of
`B P j i m` are `term P j i (72 + m) 33` and `term P j i (600 + m) 33`.
-/

namespace LearnedPerturbation

open Library.Numerics.Fourier.Fno (netMap par)

/-- The learned operator applied to the input `f`: output channel 0 of the seven layers of
`netMap` with the kinds, widths, and modes of `Learned.prediction`, the period 1, and `f` in every
input channel. -/
noncomputable def V (P : Array Float) (f : ℝ → ℝ) : ℝ → ℝ :=
  netMap P Library.Numerics.Poisson.Learned.kinds Library.Numerics.Poisson.Learned.widths
    Library.Numerics.Poisson.Learned.modes 1 (fun _ => f) 7 0

/-- `f n` for `n ≠ 8`, and `Σ_{r < 8} f r` for `n = 8`. -/
def select {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : M :=
  if n = 8 then ∑ r ∈ Finset.range 8, f r else f n

/-- The signed coefficient of the path from lifted channel `i` to row `j` through the pointwise part
of the Fourier layer:
`p(1168 + j) p(i) Σ_{c < 4} Σ_{d < 4} p(1128 + 4j + c) p(52 + 4c + d) p(16 + 8d + i)`. -/
noncomputable def a (P : Array Float) (j i : ℕ) : ℝ :=
  par P (1168 + j) * par P i *
    ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
      par P (1128 + 4 * j + c) * par P (52 + 4 * c + d) * par P (16 + 8 * d + i)

/-- The complex coefficient of the same path through the multiplier of mode index `m`, of frequency
`m - 16`: the formula of `a` with `p(52 + 4c + d)` replaced by
`p(72 + 33(4c + d) + m) + I p(600 + 33(4c + d) + m)`. -/
noncomputable def b (P : Array Float) (j i m : ℕ) : ℂ :=
  (par P (1168 + j) : ℂ) * (par P i : ℂ) *
    ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
      (par P (1128 + 4 * j + c) : ℂ) *
        ((par P (72 + 33 * (4 * c + d) + m) : ℂ) +
          Complex.I * (par P (600 + 33 * (4 * c + d) + m) : ℂ)) *
        (par P (16 + 8 * d + i) : ℂ)

/-- `a` with the joint row `j = 8` and the joint column `i = 8`. -/
noncomputable def A (P : Array Float) (j i : ℕ) : ℝ :=
  select j fun t => select i fun s => a P t s

/-- `b` with the joint row `j = 8` and the joint column `i = 8`. -/
noncomputable def B (P : Array Float) (j i m : ℕ) : ℂ :=
  select j fun t => select i fun s => b P t s m

/-- The factor of row `j` and the Fourier layer's output channel `c`. -/
noncomputable def row (P : Array Float) (j c : ℕ) : ℝ :=
  select j fun t => par P (1168 + t) * par P (1128 + 4 * t + c)

/-- The factor of column `i` and the Fourier layer's input channel `d`. -/
noncomputable def col (P : Array Float) (i d : ℕ) : ℝ :=
  select i fun t => par P t * par P (16 + 8 * d + t)

/-- `Σ_{c < 4} Σ_{d < 4} row j c · p(o + step (4c + d)) · col i d`. -/
noncomputable def term (P : Array Float) (j i o step : ℕ) : ℝ :=
  ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
    row P j c * par P (o + step * (4 * c + d)) * col P i d

end LearnedPerturbation
