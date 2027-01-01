module

public import TestSupport.FftVector.SinglePlan

@[expose] public section

/-! A counted loop over pairs of outputs separated by half the transform length. -/

namespace FftVector.Single

open Wasm LeanExe.ProofKit.Memory Library.Numerics.Fourier.Fft

def Output (A : Plan) (s : Store α) (z : Array Float) : Prop :=
  ∀ i < 2 ^ A.m, Holds s (A.data i) (sample z i) (sample z (i + 2 ^ A.m))

def Combines (A : Plan) (back : Bool) (x y z : Array Float) : Prop :=
  ∀ i < 2 ^ A.m, ∀ e < 2, sample z (i + e * 2 ^ A.m) =
    adjust back (lengthFloat A.len) ((if e = 0 then upper else lower)
      (sample x i) (sample y i) (table (A.m + 1))[i]!)

def Partial (A : Plan) (s₀ : Store α) (x y z : Array Float) (k : Nat) (s : Store α) : Prop :=
  Frame A.toLayout s₀ s ∧ ∀ i < 2 ^ A.m, Holds s (A.data i)
    (if i < k then sample z i else sample x i)
    (if i < k then sample z (i + 2 ^ A.m) else sample y i)

def loc (A : Plan) (i : Nat) := regs (A.data i) (phase A i) A.top (lengthFloat A.len)

def Inv (A : Plan) (s₀ : Store α) (x y z : Array Float) (k : Nat) (s : Store α) (l : Locals) :=
  Partial A s₀ x y z k s ∧ ∃ r, l = loc A k r

variable {α : Type} {m : Module} {s s₀ : Store α} {A : Plan} {env : HostEnv α}
  {x y z : Array Float} {k : Nat} {back : Bool}

theorem Partial.here (p : Partial A s₀ x y z k s) (hk : k < 2 ^ A.m) :
    Holds s (A.data k) (sample x k) (sample y k) := by simpa using p.2 k hk

theorem Partial.next (p : Partial A s₀ x y z k s) (hk : k < 2 ^ A.m)
    (ok : Combines A back x y z) :
    Partial A s₀ x y z (k + 1) (put s (A.data k)
      (adjust back (lengthFloat A.len) (upper (sample x k) (sample y k) (table (A.m + 1))[k]!))
      (adjust back (lengthFloat A.len) (lower (sample x k) (sample y k) (table (A.m + 1))[k]!))) := by
  have h := Layout.index hk.le
  refine ⟨p.1.trans ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i hi
    exact put_outside _ _ _ (Layout.room hk) i (by omega)
  intro i hi
  by_cases eq : i = k
  · subst i
    have left := ok k hk 0 (by decide)
    have right := ok k hk 1 (by decide)
    simp only [zero_mul, Nat.add_zero, one_mul, ↓reduceIte, Nat.one_ne_zero] at left right
    rw [ite_eq_left (by omega), ite_eq_left (by omega), left, right]
    exact put_here _ _ _ (Layout.room hk) (p.here hk).room
  · simp only [show i < k + 1 ↔ i < k by omega]
    exact (p.2 i hi).put_away _ _ (Layout.room hi) (Layout.room hk) (Layout.diff hi hk eq)

def finishId (back : Bool) := if back then 4 else 3

theorem finish_at (empty : m.imports = []) (entry : m.funcs[finishId back]? = some (finish back))
    (h : FitsPlan A) (rows : Rows A.toLayout s₀ x y) (coeff : Coefficients A s₀)
    (ok : Combines A back x y z) :
    Runs false env m (finishId back) s₀ (arguments (u A.base) A.stop A.len).reverse
      (fun last vs => Frame A.toLayout s₀ last ∧ Output A last z ∧ vs = []) := by
  apply Runs.of_wp_entry_for (f := finish back) (by simpa [empty] using entry) _ (by simp [empty])
  show wp m (finish back).body _ s₀ ((finish back).toLocals (arguments (u A.base) A.stop A.len)) env
  apply wp_finish
  rw [A.cap_eq]
  apply counted (Inv A s₀ x y z) (show 0 < 2 ^ A.m by positivity) rfl
  · refine ⟨⟨WritesRange.refl _ _ _, ?_⟩, {}, ?_⟩
    · intro i hi
      simpa only [Nat.not_lt_zero, ↓reduceIte] using rows i hi
    · simp [loc, Layout.data, phase, u]
  · rintro i st l hi ⟨p, r, rfl⟩
    apply wp_row (p.here hi) (coeff.keep h p.1 h.base i hi)
    have inc : 32 + A.data i = A.data (i + 1) := by
      change u 32 + _ = _
      rw [Layout.data, u_add, Layout.data]
      congr 1
      omega
    have step : 16 + phase A i = phase A (i + 1) := by
      change u 16 + _ = _
      rw [phase, u_add, phase]
      congr 1
      omega
    have more : A.data (i + 1) < A.top ↔ i + 1 < 2 ^ A.m := by
      rw [Layout.top, UInt32.lt_iff_toNat_lt, Layout.index hi, Layout.index le_rfl]
      omega
    rw [inc, step]
    apply wp_continue (l := loc A (i + 1) _) more hi rfl
    exact ⟨p.next hi ok, _, rfl⟩
  · rintro st l ⟨⟨frame, filled⟩, r, rfl⟩
    apply wp_nil.mpr
    refine ⟨frame, fun i hi => ?_, rfl⟩
    simpa only [ite_eq_left hi] using filled i hi

end FftVector.Single
