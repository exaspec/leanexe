module

public import TestSupport.FftVector.Conjugate
public import TestSupport.FftVector.Scalar
public import Library.Numerics.Fourier.Fft.InverseBatch
public import Library.Numerics.Fourier.Fft.InverseRadius

@[expose] public section

/-! The inverse transform and the Wasm modules that export both directions. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open LeanExe.ProofKit.Memory

variable {α : Type} {s s₀ : Store α} {A : Plan} {k : Nat} {divide : Bool}
  {x y x' y' : Array Float} {m : Wasm.Module} {rest : Program} {env : HostEnv α}
  {Q : Assertion α}

def Maps (A : Plan) (divide : Bool) (x y : Array Float) : Prop :=
  ∀ i < 2 ^ A.m, sample y i = image divide (lengthFloat A.len) (sample x i)

def Walk (A : Plan) (s₀ : Store α) (x y x' y' : Array Float) (k : Nat) (s : Store α) : Prop :=
  Frame A.toLayout s₀ s ∧ ∀ i < 2 ^ A.m, Holds s (A.data i)
    (sample (if i < k then x' else x) i) (sample (if i < k then y' else y) i)

def Plan.loc (A : Plan) (i : Nat) :=
  inverseRegs A.args (lengthFloat A.len) A.top (A.data i)

theorem Walk.here (w : Walk A s₀ x y x' y' k s) (hk : k < 2 ^ A.m) :
    Holds s (A.data k) (sample x k) (sample y k) := by
  simpa using w.2 k hk

theorem Walk.step (w : Walk A s₀ x y x' y' k s) (hk : k < 2 ^ A.m)
    (mx : Maps A divide x x') (my : Maps A divide y y') :
    Walk A s₀ x y x' y' (k + 1)
      (edit divide (lengthFloat A.len) s (A.data k) (sample x k) (sample y k)) := by
  obtain ⟨written, updated⟩ :=
    edit_spec (w.here hk) (Layout.room hk) divide (lengthFloat A.len)
  have start := Layout.index hk.le
  refine ⟨w.1.trans (written.mono (by omega) (by omega)), fun i hi => ?_⟩
  by_cases same : i = k
  · subst i
    rw [ite_eq_left (by omega), ite_eq_left (by omega), mx k hk, my k hk]
    exact updated
  · have lt : i < k + 1 ↔ i < k := by omega
    simp only [lt]
    exact (w.2 i hi).keep (Layout.room hi) written (Layout.diff hi hk same)

def WalkInv (A : Plan) (s₀ : Store α) (x y x' y' : Array Float)
    (k : Nat) (s : Store α) (l : Locals) := Walk A s₀ x y x' y' k s ∧ l = A.loc k

theorem wp_walk (ready : Ready A s₀ x y)
    (mx : Maps A divide x x') (my : Maps A divide y y')
    (done : ∀ last, Frame A.toLayout s₀ last → Ready A last x' y' →
      wp m rest Q last (A.loc (2 ^ A.m)) env) :
    wp m (.loop 0 0 (visit divide) :: rest) Q s₀
      (inverseRegs A.args (lengthFloat A.len) A.top (u A.base)) env := by
  apply counted (WalkInv A s₀ x y x' y') (show 0 < 2 ^ A.m by positivity) rfl
  · refine ⟨⟨WritesRange.refl _ _ _, ?_⟩, ?_⟩
    · intro i hi
      simpa only [Nat.not_lt_zero, ↓reduceIte] using ready.1 i hi
    · simp [Plan.loc, Layout.data]
  · rintro i st loc hi ⟨w, rfl⟩
    apply wp_visit (w.here hi)
    have inc : 32 + A.data i = A.data (i + 1) := by
      change u 32 + _ = _
      rw [Layout.data, u_add, Layout.data]
      congr 1
      omega
    have more : A.data (i + 1) < A.top ↔ i + 1 < 2 ^ A.m := by
      rw [Layout.top, UInt32.lt_iff_toNat_lt, Layout.index hi, Layout.index le_rfl]
      omega
    rw [inc]
    apply wp_continue (l := A.loc (i + 1)) more hi rfl
    exact ⟨w.step hi mx my, rfl⟩
  · rintro last loc ⟨⟨frame, h⟩, rfl⟩
    apply done last frame
    refine ⟨?_, table_keep ready.2.1 frame, Plan.preserved ready.2.2 frame⟩
    intro j hj
    simpa only [ite_eq_left hj] using h j hj

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier
open Library.Numerics.Fourier.Fft

variable {α : Type} {A : Plan} {x y : Array Float} {s : Store α}

theorem Fits.small (h : Fits A x) : x.size < 2 ^ 64 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) A.small
  rw [h.1]
  omega

theorem sample_conj {m i : Nat} (sz : x.size = 2 * 2 ^ m) (small : x.size < 2 ^ 64)
    (hi : i < 2 ^ m) (n : Float) :
    sample (Fft.conj x) i = image false n (sample x i) := by
  rw [sample, conj_get x small _ (by omega), conj_get x small _ (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega)]
  rfl

theorem sample_ifft {m i : Nat} (sz : x.size = 2 * 2 ^ m) (hm : m < 62)
    (ok : massOk x 0 x.size.toUInt64 = true) (hi : i < 2 ^ m) :
    sample (ifft x) i = image true (UInt64.ofNat (2 ^ m)).toFloat (sample (core (Fft.conj x) m) i) := by
  have bound : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  have even : (UInt64.ofNat (2 * i) % 2 == 0) = true := by
    rw [beq_iff_eq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have odd : (UInt64.ofNat (2 * i + 1) % 2 == 0) = false := by
    rw [Bool.eq_false_iff]
    intro eq
    rw [beq_iff_eq] at eq
    have k := congrArg UInt64.toNat eq
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)] at k
    simp only [UInt64.reduceToNat] at k
    omega
  have get := (ifft_get x m sz hm ok).2
  rw [sample, get _ (by omega), get _ (by omega), even, odd]
  rfl

theorem Fits.conjugate (h : Fits A x) : Maps A false x (Fft.conj x) :=
  fun _ hi => sample_conj h.1 h.small hi _

theorem Fits.finish (h : Fits A x) :
    Maps A true (core (Fft.conj x) A.m) (ifft x) := by
  intro i hi
  rw [length_eq]
  exact sample_ifft h.1 (by have := A.small; omega) h.2 hi

def AccurateInverse (A : Plan) (x : Array Float) : Prop :=
  ∀ k < 2 ^ A.m, ApproxAt (ifft x) k (Exact.ifft A.m (sig x) k) (inverseRadius x A.m)

def InverseResult (A : Plan) (s last : Store α) (x y : Array Float) (vs : List Value) : Prop :=
  Frame A.toLayout s last ∧ Ready A last (ifft x) (ifft y) ∧ vs = [] ∧
  AccurateInverse A x ∧ AccurateInverse A y

theorem inverse_at {m : Wasm.Module} (code : HasStages m)
    (entry : m.funcs[2]? = some transform) (inv : m.funcs[3]? = some inverse)
    (env : HostEnv α) (sx : Fits A x) (sy : Fits A y) (ready : Ready A s x y) :
    Runs false env m 3 s A.args.reverse (fun last => InverseResult A s last x y) := by
  apply Runs.of_wp_entry_for (f := inverse) (by simpa [code.imports] using inv) _
    (by simp [code.imports])
  show wp m inverse.body _ s (inverse.toLocals A.args) env
  unfold Plan.args
  apply wp_inverse
  rw [A.cap_eq]
  apply wp_walk ready sx.conjugate sy.conjugate
  intro st pre loaded
  apply wp_postProcess (transform_core code entry env loaded)
  rintro st' vs ⟨mid, data, rfl⟩
  refine ⟨rfl, ?_⟩
  apply wp_walk data sx.finish sy.finish
  intro last post outputs
  apply wp_nil.mpr
  have small : A.m ≤ 28 := by have := A.small; omega
  exact ⟨(pre.trans mid).trans post, outputs, rfl,
    ifft_radius x A.m sx.1 small sx.2, ifft_radius y A.m sy.1 small sy.2⟩

def paired := both butterfly
def scalar := both Scalar.butterfly

theorem pairCode : HasStages paired := ⟨vector_code rfl rfl, rfl⟩

theorem scalarCode : HasStages scalar := ⟨Scalar.compatible rfl rfl, rfl⟩

end FftVector
