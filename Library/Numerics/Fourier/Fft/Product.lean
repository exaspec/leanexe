module

public import Library.Numerics.Fourier.Fft.Unpack
public import Library.Numerics.Fourier.Fft.Inverse

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

@[inline] def complexProduct (u v : Float × Float) : Float × Float :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

noncomputable def productError (a b ea eb : ℝ) : ℝ :=
  2 * (17 / 4 * ((a + ea) * (b + eb)) / 2 ^ 53 + 3 / 2 ^ 1075) +
    ((a + ea) * eb + ea * b)

namespace PairApprox

theorem exact_pair (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) :
    PairApprox (a, b) (cpx a b) 0 := ⟨ha, hb, by simp⟩

theorem zero : PairApprox (0.0, 0.0) 0 0 := by
  have h := Reductions.Binary64.finite_zero
  refine ⟨h, h, ?_⟩
  change ‖cpx 0.0 0.0 - 0‖ ≤ 0
  have eq : cpx 0.0 0.0 = 0 :=
    Complex.ext Reductions.Binary64.value_zero Reductions.Binary64.value_zero
  simp [eq]

variable {p q : Float × Float} {x y : ℂ} {a b ea eb : ℝ}

theorem norm_le (h : PairApprox p x ea) : ‖cpx p.1 p.2‖ ≤ ‖x‖ + ea :=
  (norm_le_norm_add_norm_sub x _).trans (add_le_add_right (by rw [norm_sub_rev]; exact h.2.2) _)

theorem conjugate (h : PairApprox p x ea) : PairApprox (p.1, -p.2) (conj x) ea := by
  obtain ⟨fin, neg⟩ := neg_value p.2 h.2.1
  refine ⟨h.1, fin, ?_⟩
  change ‖cpx p.1 (-p.2) - conj x‖ ≤ ea
  rw [show cpx p.1 (-p.2) = conj (cpx p.1 p.2) from Complex.ext rfl neg,
    ← map_sub, Complex.norm_conj]
  exact h.2.2

theorem mono (h : PairApprox p x ea) (le : ea ≤ eb) : PairApprox p x eb :=
  ⟨h.1, h.2.1, h.2.2.trans le⟩

theorem mul (hp : PairApprox p x ea) (hq : PairApprox q y eb)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (safe : (a + ea) * (b + eb) ≤ 2 ^ 1010) :
    PairApprox (complexProduct p q) (x * y) (productError a b ea eb) := by
  let u := cpx p.1 p.2
  let v := cpx q.1 q.2
  have hu : ‖u‖ ≤ a + ea := hp.norm_le.trans (add_le_add_left hx _)
  have hv : ‖v‖ ≤ b + eb := hq.norm_le.trans (add_le_add_left hy _)
  have re := (dot2 p.1 p.2 q.1 q.2 _ _ hp.1 hp.2.1 hq.1 hq.2.1
    ((Complex.abs_re_le_norm _).trans hu) ((Complex.abs_im_le_norm _).trans hu)
    ((Complex.abs_re_le_norm _).trans hv) ((Complex.abs_im_le_norm _).trans hv) safe).2
  have im := (dot2 p.1 p.2 q.2 q.1 _ _ hp.1 hp.2.1 hq.2.1 hq.1
    ((Complex.abs_re_le_norm _).trans hu) ((Complex.abs_im_le_norm _).trans hu)
    ((Complex.abs_im_le_norm _).trans hv) ((Complex.abs_re_le_norm _).trans hv) safe).1
  have raw : PairApprox (complexProduct p q) (u * v)
      (2 * (17 / 4 * ((a + ea) * (b + eb)) / 2 ^ 53 + 3 / 2 ^ 1075)) := by
    apply of_coordinates
    · simpa only [u, v, Complex.mul_re, cpx_re, cpx_im] using re
    · simpa only [u, v, Complex.mul_im, cpx_re, cpx_im] using im
  apply raw.transfer
  rw [show u * v - x * y = u * (v - y) + (u - x) * y by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hu hq.2.2 (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul hp.2.2 hy (norm_nonneg _) ((norm_nonneg _).trans hp.2.2))

theorem add (hp : PairApprox p x ea) (hq : PairApprox q y eb)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (safe : a + ea + (b + eb) ≤ 2 ^ 1010) :
    PairApprox (p.1 + q.1, p.2 + q.2) (x + y) (2 * ((a + ea + (b + eb)) / 2 ^ 53) + (ea + eb)) := by
  let u := cpx p.1 p.2
  let v := cpx q.1 q.2
  let B := a + ea + (b + eb)
  have h : ‖u + v‖ ≤ B := (norm_add_le _ _).trans
    (add_le_add (hp.norm_le.trans (add_le_add_left hx _)) (hq.norm_le.trans (add_le_add_left hy _)))
  have max : B < 2 ^ 1023 := lt_of_le_of_lt safe (by norm_num)
  have r := (Complex.abs_re_le_norm _).trans h
  have i := (Complex.abs_im_le_norm _).trans h
  simp only [u, v, Complex.add_re, Complex.add_im, cpx_re, cpx_im] at r i
  have raw : PairApprox (p.1 + q.1, p.2 + q.2) (u + v) (2 * (B / 2 ^ 53)) := by
    apply of_coordinates
    · have t := fapprox_add (approx_self _ hp.1) (approx_self _ hq.1) B (by simpa only
        [add_zero] using r) max
      simpa only [zero_add, u, v, Complex.add_re, Complex.add_im, cpx_re, cpx_im] using t
    · have t := fapprox_add (approx_self _ hp.2.1) (approx_self _ hq.2.1) B (by simpa only
        [add_zero] using i) max
      simpa only [zero_add, u, v, Complex.add_re, Complex.add_im, cpx_re, cpx_im] using t
  apply raw.transfer
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hp.2.2 hq.2.2)

#print axioms mul
#print axioms add

end PairApprox

end Library.Numerics.Fourier.Fft
