module

public import Demos.ATC.BoundedReadings

@[expose] public section

/-! Cases of `Demos.ATC.BoundedReadings` with two illustrative rules.  Under `Clear` a distance is
enough when the controller can judge distances by landmarks and the distance is at least 1000 feet,
or when it is at least 3000 feet, so the true value of the fact is the easier case.  Under
`Unobstructed` a distance is enough when no obstruction is reported and the distance is at least
1000 feet, or when it is at least 3000 feet, so the false value of the fact is the easier case.
`clearTest` and `unobstructedTest` are word tests of the rules, and `clear_reads` and
`unobstructed_reads` apply `evaluate_exact` to them.  The cases state the host's tested pairs and
codes, decided in the kernel, and `equal_ends_meaning`, `threshold_meaning`, `other_direction`, and
`reversed` state the meaning of codes over the rational interval. -/

namespace Demos.ATC.BoundedReadings.Cases

/-- With landmarks at least 1000 feet, and otherwise at least 3000 feet. -/
def Clear (x : Rat) (landmarks : Bool) : Prop :=
  (landmarks = true ∧ (1000 : Rat) ≤ x) ∨ (3000 : Rat) ≤ x

/-- A word test of `Clear` on a whole distance in feet. -/
def clearTest (d : UInt64) (landmarks : Bool) : UInt64 :=
  if (landmarks && 1000 ≤ d) || 3000 ≤ d then 1 else 2

/-- Without a reported obstruction at least 1000 feet, and otherwise at least 3000 feet. -/
def Unobstructed (x : Rat) (obstruction : Bool) : Prop :=
  (obstruction = false ∧ (1000 : Rat) ≤ x) ∨ (3000 : Rat) ≤ x

/-- A word test of `Unobstructed` on a whole distance in feet. -/
def unobstructedTest (d : UInt64) (obstruction : Bool) : UInt64 :=
  if (!obstruction && 1000 ≤ d) || 3000 ≤ d then 1 else 2

/-- A test of the form `if c then 1 else 2` gives the hypothesis `sound` of `evaluate_exact` when
`c` decides `P`. -/
theorem sound_of_decides {test : UInt64 → Bool → UInt64} {P : Rat → Bool → Prop}
    {c : UInt64 → Bool → Bool} (eq : ∀ d b, test d b = if c d b then 1 else 2)
    (iff : ∀ d b, c d b = true ↔ P (d.toNat : Rat) b) (d : UInt64) (b : Bool) :
    (test d b = 1 ↔ P (d.toNat : Rat) b) ∧ (test d b = 2 ↔ ¬ P (d.toNat : Rat) b) := by
  rw [eq, ← iff]
  cases c d b <;> decide

theorem clear_mono : ∀ b x y, Clear x b → x ≤ y → Clear y b := by
  rintro b x y (⟨l, h⟩ | h) le
  · exact .inl ⟨l, Rat.le_trans h le⟩
  · exact .inr (Rat.le_trans h le)

theorem unobstructed_mono : ∀ b x y, Unobstructed x b → x ≤ y → Unobstructed y b := by
  rintro b x y (⟨l, h⟩ | h) le
  · exact .inl ⟨l, Rat.le_trans h le⟩
  · exact .inr (Rat.le_trans h le)

theorem clear_sound (d : UInt64) (b : Bool) :
    (clearTest d b = 1 ↔ Clear (d.toNat : Rat) b) ∧
      (clearTest d b = 2 ↔ ¬ Clear (d.toNat : Rat) b) :=
  sound_of_decides (test := clearTest) (P := Clear)
    (c := fun d b => (b && decide (1000 ≤ d)) || decide (3000 ≤ d)) (fun _ _ => rfl) (fun d b => by
    simp only [Clear, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      cast_le (a := 1000) (b := d) |>.symm, cast_le (a := 3000) (b := d) |>.symm]
    rfl) d b

theorem unobstructed_sound (d : UInt64) (b : Bool) :
    (unobstructedTest d b = 1 ↔ Unobstructed (d.toNat : Rat) b) ∧
      (unobstructedTest d b = 2 ↔ ¬ Unobstructed (d.toNat : Rat) b) :=
  sound_of_decides (test := unobstructedTest) (P := Unobstructed)
    (c := fun d b => (!b && decide (1000 ≤ d)) || decide (3000 ≤ d)) (fun _ _ => rfl)
    (fun d b => by
    simp only [Unobstructed, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, cast_le (a := 1000) (b := d) |>.symm,
      cast_le (a := 3000) (b := d) |>.symm]
    rfl) d b

/-- The host's code for `Clear` satisfies `Reads` on every interval and observation. -/
theorem clear_reads : ∀ lo hi observation,
    Reads lo hi observation Clear (evaluate lo hi observation clearTest) :=
  evaluate_exact clear_mono clear_sound

/-- The host's code for `Unobstructed` satisfies `Reads` on every interval and observation. -/
theorem unobstructed_reads : ∀ lo hi observation,
    Reads lo hi observation Unobstructed (evaluate lo hi observation unobstructedTest) :=
  evaluate_exact unobstructed_mono unobstructed_sound

/-- The host tests each end, low first, under each value of a missing fact, false first, a single
point once, and a stated fact alone. -/
theorem order :
    pairs 2500 3500 none = [(2500, false), (2500, true), (3500, false), (3500, true)] ∧
    pairs 2000 2000 none = [(2000, false), (2000, true)] ∧
    pairs 2500 3500 (some true) = [(2500, true), (3500, true)] := by
  decide +kernel

/-- Equal ends at 2000 feet: with the landmark fact missing the code is 4, since 2000 feet is enough
with landmarks and not without, and a stated fact settles it. -/
theorem equal_ends :
    evaluate 2000 2000 none clearTest = 4 ∧ evaluate 2000 2000 (some true) clearTest = 1 ∧
    evaluate 2000 2000 (some false) clearTest = 2 := by
  decide +kernel

theorem equal_ends_meaning :
    ((∃ x b, Fits 2000 2000 none x b ∧ Clear x b) ∧
      (∃ x b, Fits 2000 2000 none x b ∧ ¬ Clear x b)) ∧
    ((∃ x b, Fits 2000 2000 (some true) x b) ∧
      ∀ x b, Fits 2000 2000 (some true) x b → Clear x b) ∧
    ((∃ x b, Fits 2000 2000 (some false) x b) ∧
      ∀ x b, Fits 2000 2000 (some false) x b → ¬ Clear x b) :=
  ⟨(clear_reads 2000 2000 none).unknown.mp equal_ends.1,
    (clear_reads 2000 2000 (some true)).met.mp equal_ends.2.1,
    (clear_reads 2000 2000 (some false)).failed.mp equal_ends.2.2⟩

/-- The threshold of 3000 feet inside the interval from 2500 to 3500 feet: without landmarks the
code is 4, with landmarks 1, and with the fact missing 4. -/
theorem threshold :
    evaluate 2500 3500 (some false) clearTest = 4 ∧ evaluate 2500 3500 (some true) clearTest = 1 ∧
    evaluate 2500 3500 none clearTest = 4 := by
  decide +kernel

/-- Without landmarks a distance of 2999.5 feet in the interval is not enough and 3000 feet is,
and with landmarks every rational distance in the interval is enough. -/
theorem threshold_meaning :
    Fits 2500 3500 (some false) (5999 / 2) false ∧ ¬ Clear (5999 / 2) false ∧
    Fits 2500 3500 (some false) 3000 false ∧ Clear 3000 false ∧
    ((∃ x b, Fits 2500 3500 (some false) x b ∧ Clear x b) ∧
      (∃ x b, Fits 2500 3500 (some false) x b ∧ ¬ Clear x b)) ∧
    ((∃ x b, Fits 2500 3500 (some true) x b) ∧
      ∀ x b, Fits 2500 3500 (some true) x b → Clear x b) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, .inr rfl⟩, ?_,
    ⟨by decide +kernel, by decide +kernel, .inr rfl⟩, .inr (by decide +kernel),
    (clear_reads 2500 3500 (some false)).unknown.mp threshold.1,
    (clear_reads 2500 3500 (some true)).met.mp threshold.2.1⟩
  rintro (⟨l, _⟩ | h)
  · exact absurd l (by decide)
  · exact absurd h (by decide +kernel)

/-- Ends on a threshold: the closed interval includes them, so an interval that starts at 3000 feet
is enough without landmarks and a point at 1000 feet is enough with them, while a point at 2999
feet, one foot below the threshold, is not enough without them. -/
theorem ends_on_thresholds :
    evaluate 3000 3500 (some false) clearTest = 1 ∧ evaluate 1000 1000 (some true) clearTest = 1 ∧
    evaluate 2999 2999 (some false) clearTest = 2 := by
  decide +kernel

/-- Under `Unobstructed`, where the fact false is the easier case, a missing fact on the interval
from 2000 to 3500 feet gives 4: 2000 feet is enough without an obstruction and not with one. -/
theorem other_direction :
    evaluate 2000 3500 none unobstructedTest = 4 ∧
    ((∃ x b, Fits 2000 3500 none x b ∧ Unobstructed x b) ∧
      (∃ x b, Fits 2000 3500 none x b ∧ ¬ Unobstructed x b)) := by
  have h : evaluate 2000 3500 none unobstructedTest = 4 := by decide +kernel
  exact ⟨h, (unobstructed_reads 2000 3500 none).unknown.mp h⟩

/-- A reversed interval: no distance fits, and the code is 5 whatever the observation. -/
theorem reversed (observation : Option Bool) :
    evaluate 3500 2500 observation clearTest = 5 ∧ ¬ ∃ x b, Fits 3500 2500 observation x b := by
  have h : evaluate 3500 2500 observation clearTest = 5 := by
    cases observation with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  exact ⟨h, (clear_reads 3500 2500 observation).inconsistent.mp h⟩

end Demos.ATC.BoundedReadings.Cases
