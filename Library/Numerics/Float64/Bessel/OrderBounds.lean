module

public import Library.Numerics.Float64.Bessel.SeriesBounds

@[expose] public section

/-!
Rational enclosures of the real Bessel functions at a positive rational argument.
The series give orders zero and one, then the same two-term recurrence applies to
both kinds. The proof uses absolute errors throughout, including at cancellation.
No floating-point recurrence is used to compute the reference.
-/

namespace Library.Numerics.Float64.Bessel.OrderBounds

open Real LeanExe.ProofKit LeanExe.ProofKit.Bessel BesselConstants EntireSeries PolyBound
  PolyCalc TaylorRemainder EulerGamma BesselOrderN SeriesBounds

structure Ball where
  mid : ℚ
  rad : ℚ

def Covers (b : Ball) (v : ℝ) : Prop := Encl v b.mid b.rad

def point (x : ℚ) : Ball := ⟨x, 0⟩
def plus (a b : Ball) : Ball := ⟨a.mid + b.mid, a.rad + b.rad⟩
def minus (a b : Ball) : Ball := ⟨a.mid - b.mid, a.rad + b.rad⟩
def scale (q : ℚ) (a : Ball) : Ball := ⟨q * a.mid, qabs q * a.rad⟩
def times (a b : Ball) : Ball :=
  ⟨a.mid * b.mid, qabs a.mid * b.rad + qabs b.mid * a.rad + a.rad * b.rad⟩

variable {a b : Ball} {u v : ℝ}

theorem Covers.point (x : ℚ) : Covers (point x) x := Encl.exact x
theorem Covers.add (h : Covers a u) (k : Covers b v) : Covers (plus a b) (u + v) :=
  Encl.add h k
theorem Covers.sub (h : Covers a u) (k : Covers b v) : Covers (minus a b) (u - v) :=
  Encl.sub h k
theorem Covers.mul (h : Covers a u) (k : Covers b v) : Covers (times a b) (u * v) :=
  Encl.mul h k
theorem Covers.scale (q : ℚ) (h : Covers a u) : Covers (scale q a) (q * u) :=
  Encl.const_mul q h

/-- The argument of the logarithm series after dividing x/2 by 2^s. -/
def offset (x : ℚ) (s : ℕ) : ℚ := x / 2 / 2^s - 1

def logGammaTerm (x : ℚ) (s n : ℕ) : Ball :=
  let t := offset x s
  let l := (⟨evalQ (log1pCoeffs n) t, qabs t ^ (n + 1) / (1 - qabs t)⟩ : Ball)
  plus (plus l (scale s ⟨logTwo, (1 / 2) ^ 100⟩)) ⟨gammaMid, gammaRad⟩

theorem logGammaTerm_ok (x : ℚ) (s n : ℕ) (hx : 0 < x) (ht : qabs (offset x s) < 1) :
    Covers (logGammaTerm x s n) (log (x / 2) + eulerMascheroniConstant) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have ht' : |(offset x s : ℝ)| < 1 := by rw [← qabs_cast]; exact_mod_cast ht
  have h : Encl (log (1 + offset x s)) (evalQ (log1pCoeffs n) (offset x s))
      (qabs (offset x s) ^ (n + 1) / (1 - qabs (offset x s))) := by
    unfold Encl
    rw [evalQ_cast]
    push_cast [qabs_cast]
    exact log1p_remainder _ ht' n
  have h2 : Encl (log 2) logTwo ((1 / 2) ^ 100) := by
    unfold Encl
    push_cast
    exact log_two_close
  have heq : 1 + (offset x s : ℝ) = (x : ℝ) / 2 / 2 ^ s := by
    unfold offset
    push_cast
    ring
  apply Encl.congr ((h.add (h2.const_mul s)).add gamma_close)
  rw [heq, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

def ipi : Ball := ⟨piMid⁻¹, piRad / (qabs piMid * (qabs piMid - piRad))⟩
theorem ipi_ok : Covers ipi π⁻¹ := pi_encl.inv (by rw [piMid, piRad]; decide +kernel)

def poly (q : ℕ → ℚ) (z : ℚ) (n : ℕ) : Ball :=
  ⟨evalQ ((List.range n).map q) z, radius z n⟩

def jSeed (x : ℚ) (n : ℕ) : Ball × Ball :=
  let z := x ^ 2 / 4
  (poly qa0 z n, scale (x / 2) (poly qa1 z n))

def ySeed (x : ℚ) (n s l : ℕ) : Ball × Ball :=
  let z := x ^ 2 / 4
  let j := jSeed x n
  let g := logGammaTerm x s l
  (times (scale 2 ipi) (plus (times g j.1) (poly qc0 z n)),
   times ipi (minus (minus (times (scale 2 g) j.2) (point (2 / x)))
     (scale (x / 2) (poly qc1 z n))))

theorem jSeed_ok (x : ℚ) (n : ℕ) (hz : qabs (x ^ 2 / 4) ≤ 25) (hn : 10 ≤ n) :
    Covers (jSeed x n).1 (J0 x) ∧ Covers (jSeed x n).2 (J1 x) := by
  have h₀ := series entire_a0 a0_le qa0 (fun _ => rfl) _ hz n hn
  have h₁ := (series entire_a1 a1_le qa1 (fun _ => rfl) _ hz n hn).const_mul (x / 2)
  have hz' : ((x ^ 2 / 4 : ℚ) : ℝ) = (x : ℝ) ^ 2 / 4 := by push_cast; rfl
  exact ⟨h₀.congr (by rw [hz', J0]), h₁.congr (by rw [hz', J1]; push_cast; rfl)⟩

theorem ySeed_ok (x : ℚ) (n s l : ℕ) (hx : 0 < x) (hz : qabs (x ^ 2 / 4) ≤ 25)
    (hn : 10 ≤ n) (ht : qabs (offset x s) < 1) :
    Covers (ySeed x n s l).1 (Y0 x) ∧ Covers (ySeed x n s l).2 (Y1 x) := by
  obtain ⟨h₀, h₁⟩ := jSeed_ok x n hz hn
  have hg := logGammaTerm_ok x s l hx ht
  have hz' : ((x ^ 2 / 4 : ℚ) : ℝ) = (x : ℝ) ^ 2 / 4 := by push_cast; rfl
  have hc₀ : Covers (poly qc0 (x ^ 2 / 4) n) (psum c0 ((x : ℝ)^2 / 4)) :=
    (series entire_c0 c0_le qc0 (fun _ => rfl) _ hz n hn).congr (by rw [hz'])
  have hc₁ : Covers (poly qc1 (x ^ 2 / 4) n) (psum c1 ((x : ℝ)^2 / 4)) :=
    (series entire_c1 c1_le qc1 (fun _ => rfl) _ hz n hn).congr (by rw [hz'])
  refine ⟨?_, ?_⟩
  · apply Encl.congr ((ipi_ok.scale 2).mul ((hg.mul h₀).add hc₀))
    rw [Y0]; push_cast; ring
  · apply Encl.congr (ipi_ok.mul ((((hg.scale 2).mul h₁).sub (Covers.point (2 / x))).sub
      (hc₁.scale (x / 2))))
    rw [Y1]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Keep consecutive orders together so evaluation takes one recursive call per step. -/
def advance (x : ℚ) (init : Ball × Ball) : ℕ → Ball × Ball
  | 0 => init
  | k + 1 =>
    let p := advance x init k
    (p.2, minus (scale (2 * (k + 1) / x) p.2) p.1)

theorem advance_ok (x : ℚ) (f : ℕ → ℝ) (seed : Ball × Ball)
    (h : Covers seed.1 (f 0) ∧ Covers seed.2 (f 1))
    (hr : ∀ k : ℕ, f (k + 2) = 2 * (k + 1) / (x : ℝ) * f (k + 1) - f k) (n : ℕ) :
    Covers (advance x seed n).1 (f n) ∧ Covers (advance x seed n).2 (f (n + 1)) := by
  induction n with
  | zero => exact h
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    apply Encl.congr ((ih.2.scale (2 * (k + 1) / x)).sub ih.1)
    rw [hr k]
    push_cast
    rfl

theorem jn_ok (x : ℚ) (n k : ℕ) (hx : 0 < x) (hz : qabs (x ^ 2 / 4) ≤ 25) (hn : 10 ≤ n) :
    Covers (advance x (jSeed x n) k).1 (Jn k x) := by
  have h := jSeed_ok x n hz hn
  rw [← Jn_zero, ← Jn_one] at h
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  exact (advance_ok x (fun i => Jn i x) _ h (fun i => Jn_recur i x hx'.ne') k).1

theorem yn_ok (x : ℚ) (n s l k : ℕ) (hx : 0 < x) (hz : qabs (x ^ 2 / 4) ≤ 25)
    (hn : 10 ≤ n) (ht : qabs (offset x s) < 1) :
    Covers (advance x (ySeed x n s l) k).1 (Yn x k) :=
  (advance_ok x (Yn x) _ (ySeed_ok x n s l hx hz hn ht) (Yn_recur x) k).1

#print axioms jn_ok
#print axioms yn_ok

end Library.Numerics.Float64.Bessel.OrderBounds
