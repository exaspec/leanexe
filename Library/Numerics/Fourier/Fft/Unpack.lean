module

public import Library.Numerics.Fourier.Fft.Propagation
public import Library.Numerics.Fourier.Fft.Real

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

/-- The bits of both coordinates are finite, and the complex value lies in a disc. -/
def PairApprox (p : Float × Float) (x : ℂ) (E : ℝ) : Prop :=
  Finite p.1.toBits ∧ Finite p.2.toBits ∧ ‖cpx p.1 p.2 - x‖ ≤ E

theorem PairApprox.transfer {p : Float × Float} {x y : ℂ} {E D : ℝ}
    (h : PairApprox p x E) (err : ‖x - y‖ ≤ D) : PairApprox p y (E + D) :=
  ⟨h.1, h.2.1, (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add h.2.2 err)⟩

theorem PairApprox.of_coordinates {a b : Float} {x : ℂ} {E : ℝ}
    (ha : FApprox a x.re E) (hb : FApprox b x.im E) : PairApprox (a, b) x (2 * E) :=
  ⟨ha.1, hb.1, (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [two_mul]
    exact add_le_add ha.2 hb.2)⟩

namespace Packed

def even (ar ai br bi : Float) : Float × Float :=
  ((ar + br) / (2 : UInt64).toFloat, (ai - bi) / (2 : UInt64).toFloat)

def odd (ar ai br bi : Float) : Float × Float :=
  ((ai + bi) / (2 : UInt64).toFloat, (br - ar) / (2 : UInt64).toFloat)

noncomputable def halfError (B : ℝ) : ℝ := 3 * B / 2 ^ 53 + 1 / 2 ^ 1075

private theorem halve {a : Float} {x B : ℝ} (h : FApprox a x (0 + 0 + 2 * B / 2 ^ 53))
    (hx : |x| ≤ 2 * B) (hB : B ≤ 2 ^ 1001) :
    FApprox (a / (2 : UInt64).toFloat) (x / 2) (halfError B) := by
  have ht : FApprox (2 : UInt64).toFloat 2 0 := by
    have t := Reductions.Binary64.toFloat_exact (2 : UInt64) (by decide)
    norm_num at t
    exact t
  have h0 : 0 ≤ B := by linarith [abs_nonneg x]
  have u := fapprox_div h ht (2 * B) 2 hx (by norm_num) (by norm_num)
    (2 * B) (by linarith) (by linarith)
  exact u.mono (by unfold halfError; linarith)

private theorem combine {a b : Float} {x y B : ℝ}
    (ha : FApprox a x 0) (hb : FApprox b y 0) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hB : B ≤ 2 ^ 1001) :
    FApprox ((a + b) / (2 : UInt64).toFloat) ((x + y) / 2) (halfError B) ∧
    FApprox ((a - b) / (2 : UInt64).toFloat) ((x - y) / 2) (halfError B) := by
  have hp : |x + y| ≤ 2 * B := by linarith [abs_add_le x y]
  have hm : |x - y| ≤ 2 * B := by linarith [abs_sub x y]
  exact ⟨halve (fapprox_add ha hb (2 * B) (by simpa) (by linarith)) hp hB,
    halve (fapprox_sub ha hb (2 * B) (by simpa) (by linarith)) hm hB⟩

theorem exact_inputs (ar ai br bi : Float) {B : ℝ} (hB : B ≤ 2 ^ 1001)
    (har : Finite ar.toBits) (hai : Finite ai.toBits) (hbr : Finite br.toBits)
    (hbi : Finite bi.toBits) (ha : ‖cpx ar ai‖ ≤ B) (hb : ‖cpx br bi‖ ≤ B) :
    PairApprox (even ar ai br bi) ((cpx ar ai + conj (cpx br bi)) / 2) (2 * halfError B) ∧
    PairApprox (odd ar ai br bi) ((cpx ar ai - conj (cpx br bi)) / (2 * Complex.I))
      (2 * halfError B) := by
  have ex (a : Float) (ha : Finite a.toBits) : FApprox a (value a.toBits) 0 :=
    ⟨ha, by simp⟩
  have u := combine (ex ar har) (ex br hbr) ((Complex.abs_re_le_norm _).trans ha)
    ((Complex.abs_re_le_norm _).trans hb) hB
  have v := combine (ex ai hai) (ex bi hbi) ((Complex.abs_im_le_norm _).trans ha)
    ((Complex.abs_im_le_norm _).trans hb) hB
  have w := combine (ex br hbr) (ex ar har) ((Complex.abs_re_le_norm _).trans hb)
    ((Complex.abs_re_le_norm _).trans ha) hB
  constructor
  · apply PairApprox.of_coordinates
    · simpa [Complex.div_re, Complex.normSq_apply, cpx_re, cpx_im] using u.1
    · simpa [Complex.div_im, Complex.normSq_apply, cpx_re, cpx_im, sub_eq_add_neg] using v.2
  · apply PairApprox.of_coordinates
    · convert v.1 using 1
      simp [Complex.div_re, Complex.normSq_apply, cpx_re, cpx_im]
      ring
    · convert w.2 using 1
      simp [Complex.div_im, Complex.normSq_apply, cpx_re, cpx_im]
      ring

theorem unpack {ar ai br bi : Float} {x y : ℂ} {M E : ℝ}
    (ha : PairApprox (ar, ai) x E) (hb : PairApprox (br, bi) y E)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hB : M + E ≤ 2 ^ 1001) :
    PairApprox (even ar ai br bi) ((x + conj y) / 2) (2 * halfError (M + E) + E) ∧
    PairApprox (odd ar ai br bi) ((x - conj y) / (2 * Complex.I)) (2 * halfError (M + E) + E) := by
  have av : ‖cpx ar ai - x‖ ≤ E := ha.2.2
  have bv : ‖cpx br bi - y‖ ≤ E := hb.2.2
  have n {z t : ℂ} (ht : ‖t‖ ≤ M) (h : ‖z - t‖ ≤ E) : ‖z‖ ≤ M + E :=
    (norm_le_norm_add_norm_sub t z).trans (add_le_add ht (by rw [norm_sub_rev]; exact h))
  obtain ⟨p, q⟩ := exact_inputs ar ai br bi hB ha.1 ha.2.1 hb.1 hb.2.1 (n hx av) (n hy bv)
  have cb : ‖conj (cpx br bi) - conj y‖ ≤ E := by rw [← map_sub, Complex.norm_conj]; exact bv
  constructor
  · apply p.transfer
    rw [← sub_div, add_sub_add_comm, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (cpx ar ai - x) (conj (cpx br bi) - conj y)]
  · apply q.transfer
    rw [← sub_div, sub_sub_sub_comm, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_ofNat]
    linarith [norm_sub_le (cpx ar ai - x) (conj (cpx br bi) - conj y)]

noncomputable def error (M E : ℝ) : ℝ := 2 * halfError (M + E) + E

/-- Each pair of reflected frequency bins yields one bin for each real input. -/
theorem spectra {m : ℕ} {xs : Array Float} {x y : ℕ → ℝ} {M E : ℝ}
    (h : ∀ j < 2 ^ m, ApproxAt xs j (Exact.fft m (Exact.pack x y) j) E)
    (hmass : ∑ j ∈ range (2 ^ m), ‖Exact.pack x y j‖ ≤ M) (hB : M + E ≤ 2 ^ 1001)
    (k : ℕ) (hk : k < 2 ^ m) :
    let l := Exact.lag (2 ^ m) 0 k
    PairApprox (even xs[2*k]! xs[2*k+1]! xs[2*l]! xs[2*l+1]!)
        (Exact.fft m (fun i => x i) k) (error M E) ∧
    PairApprox (odd xs[2*k]! xs[2*k+1]! xs[2*l]! xs[2*l+1]!)
        (Exact.fft m (fun i => y i) k) (error M E) := by
  have get (j : ℕ) (hj : j < 2 ^ m) :
      PairApprox (xs[2*j]!, xs[2*j+1]!) (Exact.fft m (Exact.pack x y) j) E :=
    ⟨(h j hj).re, (h j hj).im, (h j hj).error⟩
  let l := Exact.lag (2 ^ m) 0 k
  have hl : l < 2 ^ m := Exact.lag_lt (by positivity) hk
  have r := unpack (get k hk) (get l hl)
    ((Exact.fft_norm _ _ _ hk).trans hmass) ((Exact.fft_norm _ _ _ hl).trans hmass) hB
  have eq := Exact.unpack_fft m x y k hk
  rw [← show (Exact.unpack m (Exact.fft m (Exact.pack x y)) k).1 =
      Exact.fft m (fun i => x i) k from congrArg Prod.fst eq,
    ← show (Exact.unpack m (Exact.fft m (Exact.pack x y)) k).2 =
      Exact.fft m (fun i => y i) k from congrArg Prod.snd eq]
  exact r

#print axioms spectra

end Packed

end Library.Numerics.Fourier.Fft
