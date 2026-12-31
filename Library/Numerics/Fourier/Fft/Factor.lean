module

public import Library.Numerics.Fourier.Fft.ExactInverse

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Exact

open Finset

theorem residue_blocks {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ j ∈ range (a * b), f j = ∑ r ∈ range a, ∑ s ∈ range b, f (a * s + r) := by
  rw [sum_comm (s := range a)]
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- For a transform of length `a*b`, residue `r` supplies a transform of length `b`.
A second transform of length `a` combines equal low frequencies. -/
theorem mixed_radix {R : Type*} [CommSemiring R] (ω : R) (a b : ℕ)
    (period : ω ^ (a * b) = 1) (x : ℕ → R) (lo hi : ℕ) :
    dftRing ω (a * b) x (lo + b * hi) =
      dftRing (ω ^ b) a (fun r =>
        dftRing (ω ^ a) b (fun s => x (a * s + r)) lo * ω ^ (r * lo)) hi := by
  unfold dftRing
  rw [residue_blocks]
  refine sum_congr rfl fun r _ => ?_
  dsimp only
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [show (a * s + r) * (lo + b * hi) =
    a * (s * lo) + r * lo + b * (r * hi) + a * b * (s * hi) by ring,
    pow_add, pow_mul ω (a * b), period, one_pow, mul_one, pow_add, pow_add,
    pow_mul ω a, pow_mul ω b]
  ring

/-- The two passes of a rectangular transform use independent frequencies. -/
noncomputable def fft2 (a b : ℕ) (x : ℕ → ℕ → ℂ) (p q : ℕ) : ℂ :=
  fft a (fun i => fft b (x i) q) p

noncomputable def ifft2 (a b : ℕ) (x : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ifft b (fun q => ifft a (fun p => x p q) i) j

theorem fft2_eq (a b : ℕ) (x : ℕ → ℕ → ℂ) {p q : ℕ}
    (hp : p < 2 ^ a) (hq : q < 2 ^ b) :
    fft2 a b x p q = ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b),
      x i j * Complex.exp (-2 * Real.pi * Complex.I * (i * (p : ℂ) / 2 ^ a + j * (q : ℂ) / 2 ^ b)) := by
  rw [fft2, fft_eq_dft _ _ _ hp, dft]
  refine sum_congr rfl fun i _ => ?_
  rw [fft_eq_dft _ _ _ hq, dft, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem ifft2_fft2 (a b : ℕ) (x : ℕ → ℕ → ℂ) {i j : ℕ}
    (hi : i < 2 ^ a) (hj : j < 2 ^ b) : ifft2 a b (fft2 a b x) i j = x i j := by
  unfold ifft2 fft2
  simp_rw [ifft_fft a _ i hi]
  exact ifft_fft b (x i) j hj

theorem fft2_ifft2 (a b : ℕ) (x : ℕ → ℕ → ℂ) {p q : ℕ}
    (hp : p < 2 ^ a) (hq : q < 2 ^ b) : fft2 a b (ifft2 a b x) p q = x p q := by
  unfold fft2 ifft2
  simp_rw [fft_ifft b _ q hq]
  exact fft_ifft a (fun i => x i q) p hp

#print axioms mixed_radix
#print axioms fft2_eq
#print axioms ifft2_fft2
#print axioms fft2_ifft2

end Library.Numerics.Fourier.Fft.Exact
