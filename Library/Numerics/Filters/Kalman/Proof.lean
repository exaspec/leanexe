module

public import Library.Numerics.Filters.Kalman.Program
public import Library.Numerics.Filters.Kalman.Spec
public import Library.Numerics.Filters.Kalman.Controller

@[expose] public section

namespace Library.Numerics.Filters.Kalman
open Library.Numerics.Interval

/-- Arithmetic interface of the proof. A rejected interval may represent
any value. Soundness.lean discharges these laws for binary64 endpoints. -/
structure Laws (val : Float → ℝ) (E : Interval → ℝ → Prop) : Prop where
  pt : ∀ x, E (point x) (val x)
  plus : ∀ {a b x y}, E a x → E b y → E (add a b) (x + y)
  prod : ∀ {a b x y}, E a x → E b y → E (mul a b) (x * y)
  quot : ∀ {a b x y}, E a x → E b y → E (div a b) (x / y)
  clip : ∀ {a x}, E a x → 0 ≤ x → E (clamp a 0.0 a.hi) x

def Rep (E : Interval → ℝ → Prop) (s : State) (m : Model.Estimate) : Prop :=
  s.status = 0 → s.mean.status = 0 ∧ s.variance.status = 0 ∧
    E s.mean m.mean ∧ E s.variance m.variance ∧ 0 ≤ m.variance

variable {val : Float → ℝ} {E : Interval → ℝ → Prop}

theorem step_sound (ar : Laws val E) {s : State} {m : Model.Estimate}
    (hs : Rep E s m) {q r : Float} (hq : 0 ≤ val q) (hr : 0 < val r) (z : Float) :
    Rep E (step s q r z) (Model.step (val q) (val r) m (val z)) := by
  unfold Rep step
  split
  · rename_i ok
    obtain ⟨_, _, hx, hv, h0⟩ := hs (beq_iff_eq.mp ok)
    have hp := add_nonneg h0 hq
    have pa := ar.clip (ar.plus hv (ar.pt q)) hp
    have den := ar.plus pa (ar.pt r)
    have kg := ar.quot pa den
    have mean := ar.plus (ar.prod (ar.quot (ar.pt r) den) hx) (ar.prod kg (ar.pt z))
    have v := Model.variance_nonneg hp hr
    have post := ar.clip (ar.prod kg (ar.pt r)) v
    rw [← show Model.gain (m.variance + val q) (val r) =
        (m.variance + val q) / (m.variance + val q + val r) from rfl,
        Model.weighted hp hr] at mean
    split
    · dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact fun _ => ⟨h.1, h.2, mean, post, v⟩
      · simp
    · simp
  · rename_i bad
    exact fun h => False.elim (bad (beq_iff_eq.mpr h))

theorem run_sound (ar : Laws val E) (x p q r : Float) (zs : Array Float)
    (hp : 0 ≤ val p) (hq : 0 ≤ val q) (hr : 0 < val r) :
    Rep E (run x p q r zs)
      (Model.run (val q) (val r) ⟨val x, val p⟩ (zs.toList.map val)) := by
  have init : Rep E (start x p) ⟨val x, val p⟩ := by
    unfold Rep start
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact fun _ => ⟨by simp [point, h.1.1], by simp [point, h.1.2], ar.pt x, ar.pt p, hp⟩
    · simp
  suffices ∀ (ls : List Float) (s : State) (m : Model.Estimate), Rep E s m →
      Rep E (ls.foldl (fun a z => step a q r z) s)
        ((ls.map val).foldl (Model.step (val q) (val r)) m) by
    unfold run Model.run
    rw [← Array.foldl_toList]
    exact this _ _ _ init
  intro ls
  induction ls with
  | nil => exact fun _ _ h => h
  | cons z zs ih => exact fun _ _ h => ih _ _ (step_sound ar h hq hr z)

/-- The integer controller is the quantized steady-state real filter. -/
theorem steady (x z : ℝ) :
    Model.step 2 4 ⟨x, 2⟩ z = ⟨(x + z) / 2, 2⟩ := by
  simp only [Model.step, Model.correct, Model.gain, Model.Estimate.mk.injEq]
  constructor <;> ring

#print axioms step_sound
#print axioms run_sound
#print axioms steady
/-- Quantization errors contract by 1/2 at every tick. This is the
distance from the unrounded filter on *the same* stream, not a bound
on the distance from the signal. -/
theorem controller_error (s : UInt64) (zs : List UInt64) :
    |((zs.foldl tick s).toNat : ℝ) -
      (Model.run 2 4 ⟨s.toNat, 2⟩ (zs.map fun z => (z.toNat : ℝ))).mean| < 1 := by
  suffices ∀ (l : List UInt64) (a : UInt64) (x : ℝ), |(a.toNat : ℝ) - x| < 1 →
      |((l.foldl tick a).toNat : ℝ) -
        (Model.run 2 4 ⟨x, 2⟩ (l.map fun z => (z.toNat : ℝ))).mean| < 1 by
    exact this zs s s.toNat (by simp)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons z zs ih =>
    intro a x h
    simp only [Model.run, List.foldl_cons, List.map_cons, steady]
    apply ih
    obtain ⟨a1, a2⟩ := tick_error a z
    have h1 : 2 * ((tick a z).toNat : ℝ) ≤ (a.toNat : ℝ) + z.toNat + 1 := by
      exact_mod_cast a1
    have h2 : (a.toNat : ℝ) + z.toNat ≤ 2 * ((tick a z).toNat : ℝ) + 1 := by
      exact_mod_cast a2
    rw [abs_lt] at h ⊢
    constructor <;> linarith

#print axioms controller_error
end Library.Numerics.Filters.Kalman
