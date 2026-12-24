module

public import Demos.ATC.TakeoffWeather
public import Demos.ATC.TakeoffWeatherWords

@[expose] public section

/-! The takeoff weather words against the predicates on arbitrary words.  For each test, a
malformed word gives 0, and on valid words the reply is 1 exactly when the predicate holds of the
decoded facts and 2 exactly when it fails.  The tests over Boolean and code words are checked by a
kernel table over their valid words; the minima and the runway visual range by case analysis. -/

namespace Demos.ATC.TakeoffWeather

open Demos.ATC.TakeoffWeather.Words

/-! ## Decoding -/

def partOf (w : UInt64) : Part :=
  if w = 121 then .p121 else if w = 125 then .p125 else if w = 129 then .p129
  else if w = 135 then .p135 else .p91

def part4Of (w : UInt64) : Part4 :=
  if w = 129 then .p129 else if w = 135 then .p135 else .p121

def sourceOf (w : UInt64) : Source :=
  if w = 1 then .service else if w = 2 then .serviceApproved
  else if w = 3 then .administratorApproved else .other

/-- A part word. -/
def PartWord (w : UInt64) : Prop := w = 91 ∨ w = 121 ∨ w = 125 ∨ w = 129 ∨ w = 135

def bits : List UInt64 := [0, 1]

def parts : List UInt64 := [91, 121, 125, 129, 135]

theorem mem_bits {w : UInt64} (h : w ≤ 1) : w ∈ bits := by
  have := UInt64.le_iff_toNat_le.mp h
  simp at this
  have e : w = (w.toNat).toUInt64 := by simp
  rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h | h <;> rw [h] at e <;> subst e <;>
    simp [bits]

theorem bit_ok {w : UInt64} : bitOk w = true ↔ w ≤ 1 := by simp [bitOk]

theorem part_ok {w : UInt64} : partOk w = true ↔ PartWord w := by
  simp [partOk, PartWord, or_assoc]

theorem mem_parts {w : UInt64} (h : PartWord w) : w ∈ parts := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [parts]

/-! ## 91.175(f) -/

theorem scope_table :
    (([1, 2] : List UInt64).all fun sel => parts.all fun part => bits.all fun ifr =>
      bits.all fun civil => decide (
        (sel = 1 → (scope sel part ifr civil = 1 ↔ Scope (partOf part) (ifr = 1) (civil = 1)) ∧
          (scope sel part ifr civil = 2 ↔ ¬Scope (partOf part) (ifr = 1) (civil = 1))) ∧
        (sel = 2 → (scope sel part ifr civil = 1 ↔ Scope4 (partOf part) (ifr = 1) (civil = 1)) ∧
          (scope sel part ifr civil = 2 ↔ ¬Scope4 (partOf part) (ifr = 1) (civil = 1))))) =
      true := by
  decide +kernel

/-- The scope test of 91.175(f): 0 for a malformed word; with selector 1, the scope of (f)(1)
through (3), and with selector 2, that of (f)(4). -/
theorem scope_spec (sel part ifr civil : UInt64) :
    (¬((sel = 1 ∨ sel = 2) ∧ PartWord part ∧ ifr ≤ 1 ∧ civil ≤ 1) → scope sel part ifr civil = 0) ∧
    ((sel = 1 ∨ sel = 2) ∧ PartWord part ∧ ifr ≤ 1 ∧ civil ≤ 1 →
      (sel = 1 → (scope sel part ifr civil = 1 ↔ Scope (partOf part) (ifr = 1) (civil = 1)) ∧
        (scope sel part ifr civil = 2 ↔ ¬Scope (partOf part) (ifr = 1) (civil = 1))) ∧
      (sel = 2 → (scope sel part ifr civil = 1 ↔ Scope4 (partOf part) (ifr = 1) (civil = 1)) ∧
        (scope sel part ifr civil = 2 ↔ ¬Scope4 (partOf part) (ifr = 1) (civil = 1)))) := by
  have ok : ((sel == 1 || sel == 2) && partOk part && bitOk ifr && bitOk civil) = true ↔
      ((sel = 1 ∨ sel = 2) ∧ PartWord part ∧ ifr ≤ 1 ∧ civil ≤ 1) := by
    simp [bitOk, partOk, PartWord, and_assoc, or_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [scope, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨hs, hp, hi, hc⟩
    have t := scope_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    refine t sel ?_ part (mem_parts hp) ifr (mem_bits hi) civil (mem_bits hc)
    rcases hs with rfl | rfl <;> simp

theorem answer_spec (b : Bool) : (answer b = 1 ↔ b = true) ∧ (answer b = 2 ↔ b = false) := by
  cases b <;> decide

/-- The default minimum of 91.175(f)(2) on words: the required eighths against the visibility. -/
theorem default_spec (h e v : UInt64) :
    ((if (h == 1 || decide (2 < e)) = true then (4 : UInt64) else 8) ≤ v) ↔
      ((¬h = 1 ∧ e.toNat ≤ 2 → 8 ≤ v.toNat) ∧ (h = 1 ∨ 2 < e.toNat → 4 ≤ v.toNat)) := by
  by_cases c : (h == 1 || decide (2 < e)) = true
  · simp only [c, ↓reduceIte, UInt64.le_iff_toNat_le]
    have c' : h = 1 ∨ 2 < e.toNat := by simpa [UInt64.lt_iff_toNat_lt] using c
    have four : (4 : UInt64).toNat = 4 := rfl
    rw [four]
    constructor
    · intro hv
      refine ⟨fun ⟨n1, n2⟩ => ?_, fun _ => hv⟩
      rcases c' with c' | c'
      · exact absurd c' n1
      · omega
    · rintro ⟨-, b⟩
      exact b c'
  · simp only [c, Bool.false_eq_true, ↓reduceIte, UInt64.le_iff_toNat_le]
    have c' : ¬h = 1 ∧ e.toNat ≤ 2 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at c
      exact ⟨c.1, by have := c.2; rw [UInt64.lt_iff_toNat_lt] at this; simpa using this⟩
    have eight : (8 : UInt64).toNat = 8 := rfl
    rw [eight]
    constructor
    · intro hv
      exact ⟨fun _ => hv, fun x => by
        rcases x with x | x
        · exact absurd x c'.1
        · omega⟩
    · rintro ⟨a, -⟩
      exact a c'

/-- 91.175(f)(1) and (2): 0 for a malformed Boolean word, and otherwise 1 exactly when `Minima`
holds of the decoded facts, the engine count, and the visibility in eighths. -/
theorem minima_spec (prescribed meets authorized helicopter engines visibility : UInt64) :
    (¬(prescribed ≤ 1 ∧ meets ≤ 1 ∧ authorized ≤ 1 ∧ helicopter ≤ 1) →
      minima prescribed meets authorized helicopter engines visibility = 0) ∧
    (prescribed ≤ 1 ∧ meets ≤ 1 ∧ authorized ≤ 1 ∧ helicopter ≤ 1 →
      (minima prescribed meets authorized helicopter engines visibility = 1 ↔
        Minima (prescribed = 1) (meets = 1) (authorized = 1) (helicopter = 1) engines.toNat
          visibility.toNat) ∧
      (minima prescribed meets authorized helicopter engines visibility = 2 ↔
        ¬Minima (prescribed = 1) (meets = 1) (authorized = 1) (helicopter = 1) engines.toNat
          visibility.toNat)) := by
  have ok : (bitOk prescribed && bitOk meets && bitOk authorized && bitOk helicopter) = true ↔
      (prescribed ≤ 1 ∧ meets ≤ 1 ∧ authorized ≤ 1 ∧ helicopter ≤ 1) := by
    simp [bitOk, and_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [minima, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨hp, hm, ha, hh⟩
    have e : (bitOk prescribed && bitOk meets && bitOk authorized && bitOk helicopter) = true :=
      ok.mpr ⟨hp, hm, ha, hh⟩
    have bp := mem_bits hp
    simp only [bits, List.mem_cons, List.not_mem_nil, or_false] at bp
    rcases bp with rfl | rfl
    · have run : minima 0 meets authorized helicopter engines visibility =
          answer (decide ((if (helicopter == 1 || decide (2 < engines)) = true then (4 : UInt64)
            else 8) ≤ visibility)) := by
        simp only [minima, e, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show ((0 : UInt64) == 1) = false from rfl]
      have spec : Minima ((0 : UInt64) = 1) (meets = 1) (authorized = 1) (helicopter = 1)
          engines.toNat visibility.toNat ↔ ((¬helicopter = 1 ∧ engines.toNat ≤ 2 →
            8 ≤ visibility.toNat) ∧
            (helicopter = 1 ∨ 2 < engines.toNat → 4 ≤ visibility.toNat)) := by
        simp [Minima]
      rw [run, spec, ← default_spec helicopter engines visibility]
      obtain ⟨a1, a2⟩ := answer_spec (decide ((if (helicopter == 1 || decide (2 < engines)) = true
        then (4 : UInt64) else 8) ≤ visibility))
      rw [a1, a2]
      simp
    · have run : minima 1 meets authorized helicopter engines visibility =
          answer (meets == 1 || authorized == 1) := by
        simp only [minima, e, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      have spec : Minima ((1 : UInt64) = 1) (meets = 1) (authorized = 1) (helicopter = 1)
          engines.toNat visibility.toNat ↔ (meets = 1 ∨ authorized = 1) := by
        simp [Minima]
      rw [run, spec]
      obtain ⟨a1, a2⟩ := answer_spec (meets == 1 || authorized == 1)
      rw [a1, a2]
      simp

theorem departure_table :
    (bits.all fun p => bits.all fun u => bits.all fun a => decide (
      (departure p u a = 1 ↔ Departure (p = 1) (u = 1) (a = 1)) ∧
        (departure p u a = 2 ↔ ¬Departure (p = 1) (u = 1) (a = 1)))) = true := by
  decide +kernel

/-- 91.175(f)(3). -/
theorem departure_spec (published uses assigned : UInt64) :
    (¬(published ≤ 1 ∧ uses ≤ 1 ∧ assigned ≤ 1) → departure published uses assigned = 0) ∧
    (published ≤ 1 ∧ uses ≤ 1 ∧ assigned ≤ 1 →
      (departure published uses assigned = 1 ↔
        Departure (published = 1) (uses = 1) (assigned = 1)) ∧
      (departure published uses assigned = 2 ↔
        ¬Departure (published = 1) (uses = 1) (assigned = 1))) := by
  have ok : (bitOk published && bitOk uses && bitOk assigned) = true ↔
      (published ≤ 1 ∧ uses ≤ 1 ∧ assigned ≤ 1) := by simp [bitOk, and_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [departure, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2, h3⟩
    have t := departure_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2) _ (mem_bits h3)

/-- A part word that 91.175(f)(4) names. -/
def Part4Word (w : UInt64) : Prop := w = 121 ∨ w = 129 ∨ w = 135

theorem obstacle_table :
    (([121, 129, 135] : List UInt64).all fun part => bits.all fun p => bits.all fun s =>
      bits.all fun h => bits.all fun a => decide (
        (obstacle part p s h a = 1 ↔ Obstacle (part4Of part) (p = 1) (s = 1) (h = 1) (a = 1)) ∧
          (obstacle part p s h a = 2 ↔
            ¬Obstacle (part4Of part) (p = 1) (s = 1) (h = 1) (a = 1)))) = true := by
  decide +kernel

/-- 91.175(f)(4): 0 for a malformed word or a part that (f)(4) does not name. -/
theorem obstacle_spec (part procedure subpartI homeState assigned : UInt64) :
    (¬(Part4Word part ∧ procedure ≤ 1 ∧ subpartI ≤ 1 ∧ homeState ≤ 1 ∧ assigned ≤ 1) →
      obstacle part procedure subpartI homeState assigned = 0) ∧
    (Part4Word part ∧ procedure ≤ 1 ∧ subpartI ≤ 1 ∧ homeState ≤ 1 ∧ assigned ≤ 1 →
      (obstacle part procedure subpartI homeState assigned = 1 ↔
        Obstacle (part4Of part) (procedure = 1) (subpartI = 1) (homeState = 1) (assigned = 1)) ∧
      (obstacle part procedure subpartI homeState assigned = 2 ↔
        ¬Obstacle (part4Of part) (procedure = 1) (subpartI = 1) (homeState = 1)
          (assigned = 1))) := by
  have ok : ((part == 121 || part == 129 || part == 135) && bitOk procedure && bitOk subpartI &&
      bitOk homeState && bitOk assigned) = true ↔
      (Part4Word part ∧ procedure ≤ 1 ∧ subpartI ≤ 1 ∧ homeState ≤ 1 ∧ assigned ≤ 1) := by
    simp [bitOk, Part4Word, and_assoc, or_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [obstacle, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨hp, h1, h2, h3, h4⟩
    have t := obstacle_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t part (by rcases hp with rfl | rfl | rfl <;> simp) _ (mem_bits h1) _ (mem_bits h2) _
      (mem_bits h3) _ (mem_bits h4)

/-! ## 91.175(h) -/

theorem conversion_table :
    (bits.all fun p => bits.all fun r => bits.all fun c => decide (
      (conversion p r c = 1 ↔ Conversion (p = 1) (r = 1) (c = 1)) ∧
        (conversion p r c = 2 ↔ ¬Conversion (p = 1) (r = 1) (c = 1)))) = true := by
  decide +kernel

/-- The scope of the conversion of 91.175(h). -/
theorem conversion_spec (prescribed reported categoryII : UInt64) :
    (¬(prescribed ≤ 1 ∧ reported ≤ 1 ∧ categoryII ≤ 1) →
      conversion prescribed reported categoryII = 0) ∧
    (prescribed ≤ 1 ∧ reported ≤ 1 ∧ categoryII ≤ 1 →
      (conversion prescribed reported categoryII = 1 ↔
        Conversion (prescribed = 1) (reported = 1) (categoryII = 1)) ∧
      (conversion prescribed reported categoryII = 2 ↔
        ¬Conversion (prescribed = 1) (reported = 1) (categoryII = 1))) := by
  have ok : (bitOk prescribed && bitOk reported && bitOk categoryII) = true ↔
      (prescribed ≤ 1 ∧ reported ≤ 1 ∧ categoryII ≤ 1) := by simp [bitOk, and_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [conversion, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2, h3⟩
    have t := conversion_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2) _ (mem_bits h3)

/-- The rows of the table of 91.175(h), and no others. -/
theorem rvr_rows (r v : Nat) :
    RvrRow r v ↔ (r = 1600 ∧ v = 2) ∨ (r = 2400 ∧ v = 4) ∨ (r = 3200 ∧ v = 5) ∨
      (r = 4000 ∧ v = 6) ∨ (r = 4500 ∧ v = 7) ∨ (r = 5000 ∧ v = 8) ∨ (r = 6000 ∧ v = 10) := by
  simp [RvrRow, rvrTable]

theorem row_case {w t : UInt64} {r q : Nat} (hw : w.toNat = r) (ht : rvrVisibility w = t)
    (hq : t.toNat = q) (hq0 : q ≠ 0) (rows : ∀ v, RvrRow r v ↔ v = q) :
    (rvrVisibility w = 0 ↔ ¬HasRow w.toNat) ∧
      ∀ v : Nat, RvrRow w.toNat v ↔ rvrVisibility w ≠ 0 ∧ (rvrVisibility w).toNat = v := by
  have t0 : t ≠ 0 := fun z => hq0 (by rw [← hq, z]; rfl)
  rw [hw, ht]
  refine ⟨iff_of_false t0 (fun n => n ⟨q, (rows q).mpr rfl⟩), fun v => ?_⟩
  rw [rows v, hq]
  exact ⟨fun e => ⟨t0, e.symm⟩, fun ⟨_, e⟩ => e.symm⟩

/-- The table's word for a runway visual range: the visibility of its row, and 0 without one. -/
theorem rvrVisibility_spec (rvr : UInt64) :
    (rvrVisibility rvr = 0 ↔ ¬HasRow rvr.toNat) ∧
      ∀ v : Nat, RvrRow rvr.toNat v ↔ rvrVisibility rvr ≠ 0 ∧ (rvrVisibility rvr).toNat = v := by
  by_cases h1 : rvr = 1600
  · subst h1; exact row_case (t := 2) (q := 2) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h2 : rvr = 2400
  · subst h2; exact row_case (t := 4) (q := 4) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h3 : rvr = 3200
  · subst h3; exact row_case (t := 5) (q := 5) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h4 : rvr = 4000
  · subst h4; exact row_case (t := 6) (q := 6) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h5 : rvr = 4500
  · subst h5; exact row_case (t := 7) (q := 7) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h6 : rvr = 5000
  · subst h6; exact row_case (t := 8) (q := 8) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  by_cases h7 : rvr = 6000
  · subst h7; exact row_case (t := 10) (q := 10) rfl (by decide) rfl (by decide)
      fun v => by simp [rvr_rows]
  have n1 : rvr.toNat ≠ 1600 := fun e => h1 (UInt64.toNat_inj.mp (by simpa using e))
  have n2 : rvr.toNat ≠ 2400 := fun e => h2 (UInt64.toNat_inj.mp (by simpa using e))
  have n3 : rvr.toNat ≠ 3200 := fun e => h3 (UInt64.toNat_inj.mp (by simpa using e))
  have n4 : rvr.toNat ≠ 4000 := fun e => h4 (UInt64.toNat_inj.mp (by simpa using e))
  have n5 : rvr.toNat ≠ 4500 := fun e => h5 (UInt64.toNat_inj.mp (by simpa using e))
  have n6 : rvr.toNat ≠ 5000 := fun e => h6 (UInt64.toNat_inj.mp (by simpa using e))
  have n7 : rvr.toNat ≠ 6000 := fun e => h7 (UInt64.toNat_inj.mp (by simpa using e))
  have z : rvrVisibility rvr = 0 := by simp [rvrVisibility, h1, h2, h3, h4, h5, h6, h7]
  have none : ∀ v, ¬RvrRow rvr.toNat v := fun v hv => by
    simp [rvr_rows, n1, n2, n3, n4, n5, n6, n7] at hv
  exact ⟨iff_of_true z fun ⟨v, hv⟩ => none v hv,
    fun v => iff_of_false (none v) fun ⟨ne, _⟩ => ne z⟩

/-- The table of 91.175(h) on any word: status 1 and the row's visibility exactly for the pairs of
the table, and status 6 and 0 for a runway visual range without a row; no other pair succeeds. -/
theorem rvrRow_spec (rvr : UInt64) :
    ((rvrRow rvr).1 = 1 ↔ HasRow rvr.toNat) ∧ ((rvrRow rvr).1 = 6 ↔ ¬HasRow rvr.toNat) ∧
      (¬HasRow rvr.toNat → (rvrRow rvr).2 = 0) ∧
      ∀ v : Nat, ((rvrRow rvr).1 = 1 ∧ (rvrRow rvr).2.toNat = v) ↔ RvrRow rvr.toNat v := by
  obtain ⟨z, rows⟩ := rvrVisibility_spec rvr
  by_cases h : rvrVisibility rvr = 0
  · have nh := z.mp h
    have r : rvrRow rvr = (6, 0) := by simp [rvrRow, h]
    rw [r]
    refine ⟨iff_of_false (by decide) nh, iff_of_true rfl nh, fun _ => rfl, fun v => ?_⟩
    exact iff_of_false (fun ⟨e, _⟩ => absurd e (by decide)) (fun hv => nh ⟨v, hv⟩)
  · have hh : HasRow rvr.toNat := Classical.byContradiction fun n => h (z.mpr n)
    have r : rvrRow rvr = (1, rvrVisibility rvr) := by simp [rvrRow, h]
    rw [r]
    refine ⟨iff_of_true rfl hh, iff_of_false (by simp) (fun n => n hh), fun n => absurd hh n,
      fun v => ?_⟩
    rw [rows v]
    exact ⟨fun ⟨_, e⟩ => ⟨h, e⟩, fun ⟨_, e⟩ => ⟨rfl, e⟩⟩

/-- The visibility test of 91.175(h) on any words: 6 exactly without a row, and otherwise 1
exactly when the measured ground visibility is at least the converted minimum. -/
theorem visibility_spec (rvr measured : UInt64) :
    (visibility rvr measured = 6 ↔ ¬HasRow rvr.toNat) ∧
      (visibility rvr measured = 1 ↔ VisibilityMeets rvr.toNat measured.toNat) ∧
      (visibility rvr measured = 2 ↔
        HasRow rvr.toNat ∧ ¬VisibilityMeets rvr.toNat measured.toNat) := by
  obtain ⟨z, rows⟩ := rvrVisibility_spec rvr
  by_cases h : rvrVisibility rvr = 0
  · have nh := z.mp h
    have r : visibility rvr measured = 6 := by simp [visibility, h]
    rw [r]
    refine ⟨iff_of_true rfl nh, iff_of_false (by decide) ?_, iff_of_false (by decide) ?_⟩
    · rintro ⟨v, hv, -⟩
      exact nh ⟨v, hv⟩
    · rintro ⟨hh, -⟩
      exact nh hh
  · have hh : HasRow rvr.toNat := Classical.byContradiction fun n => h (z.mpr n)
    have row := (rows (rvrVisibility rvr).toNat).mpr ⟨h, rfl⟩
    have meets : VisibilityMeets rvr.toNat measured.toNat ↔
        (rvrVisibility rvr).toNat ≤ measured.toNat := by
      constructor
      · rintro ⟨v, hv, le⟩
        obtain ⟨-, e⟩ := (rows v).mp hv
        rw [e]
        exact le
      · intro le
        exact ⟨_, row, le⟩
    have r : visibility rvr measured = answer (rvrVisibility rvr ≤ measured) := by
      simp [visibility, h]
    rw [r, meets]
    by_cases le : (rvrVisibility rvr).toNat ≤ measured.toNat
    · have le' : rvrVisibility rvr ≤ measured := UInt64.le_iff_toNat_le.mpr le
      simp [answer, le', le, hh]
    · have le' : ¬rvrVisibility rvr ≤ measured := fun x => le (UInt64.le_iff_toNat_le.mp x)
      simp [answer, le', le, hh]

/-! ## Parts 121, 125, and 135 -/

theorem weather121_table :
    (bits.all fun s => bits.all fun m => bits.all fun p => bits.all fun c => decide (
      (weather121 s m p c = 1 ↔ Weather121 (s = 1) (m = 1) (p = 1) (c = 1)) ∧
        (weather121 s m p c = 2 ↔ ¬Weather121 (s = 1) (m = 1) (p = 1) (c = 1)))) = true := by
  decide +kernel

/-- 121.651(a). -/
theorem weather121_spec (specified meetsSpecs meetsParts cleared : UInt64) :
    (¬(specified ≤ 1 ∧ meetsSpecs ≤ 1 ∧ meetsParts ≤ 1 ∧ cleared ≤ 1) →
      weather121 specified meetsSpecs meetsParts cleared = 0) ∧
    (specified ≤ 1 ∧ meetsSpecs ≤ 1 ∧ meetsParts ≤ 1 ∧ cleared ≤ 1 →
      (weather121 specified meetsSpecs meetsParts cleared = 1 ↔
        Weather121 (specified = 1) (meetsSpecs = 1) (meetsParts = 1) (cleared = 1)) ∧
      (weather121 specified meetsSpecs meetsParts cleared = 2 ↔
        ¬Weather121 (specified = 1) (meetsSpecs = 1) (meetsParts = 1) (cleared = 1))) := by
  have ok : (bitOk specified && bitOk meetsSpecs && bitOk meetsParts && bitOk cleared) = true ↔
      (specified ≤ 1 ∧ meetsSpecs ≤ 1 ∧ meetsParts ≤ 1 ∧ cleared ≤ 1) := by
    simp [bitOk, and_assoc]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [weather121, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2, h3, h4⟩
    have t := weather121_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2) _ (mem_bits h3) _ (mem_bits h4)

theorem weather125_table :
    (bits.all fun m => bits.all fun c => decide (
      (weather125 m c = 1 ↔ Weather125 (m = 1) (c = 1)) ∧
        (weather125 m c = 2 ↔ ¬Weather125 (m = 1) (c = 1)))) = true := by
  decide +kernel

/-- 125.381(a)(1). -/
theorem weather125_spec (meetsSpecs cleared : UInt64) :
    (¬(meetsSpecs ≤ 1 ∧ cleared ≤ 1) → weather125 meetsSpecs cleared = 0) ∧
    (meetsSpecs ≤ 1 ∧ cleared ≤ 1 →
      (weather125 meetsSpecs cleared = 1 ↔ Weather125 (meetsSpecs = 1) (cleared = 1)) ∧
      (weather125 meetsSpecs cleared = 2 ↔ ¬Weather125 (meetsSpecs = 1) (cleared = 1))) := by
  have ok : (bitOk meetsSpecs && bitOk cleared) = true ↔ (meetsSpecs ≤ 1 ∧ cleared ≤ 1) := by
    simp [bitOk]
  constructor
  · intro h
    have e := Bool.eq_false_iff.mpr fun e => h (ok.mp e)
    simp only [weather125, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2⟩
    have t := weather125_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2)

theorem source_table :
    (([1, 2, 3, 4] : List UInt64).all fun s => decide (
      (source s = 1 ↔ Approved (sourceOf s)) ∧ (source s = 2 ↔ ¬Approved (sourceOf s)))) =
      true := by
  decide +kernel

/-- The source of 121.651(a) and 135.225(a)(1): 0 for a word outside 1 through 4. -/
theorem source_spec (s : UInt64) :
    (¬(1 ≤ s ∧ s ≤ 4) → source s = 0) ∧
      (1 ≤ s ∧ s ≤ 4 → (source s = 1 ↔ Approved (sourceOf s)) ∧
        (source s = 2 ↔ ¬Approved (sourceOf s))) := by
  constructor
  · intro h
    have e : (decide (1 ≤ s) && decide (s ≤ 4)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Decidable.byContradiction fun c => h ⟨Decidable.byContradiction fun n => c (.inl n),
        Decidable.byContradiction fun n => c (.inr n)⟩
    simp only [source, e, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2⟩
    have t := source_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    refine t s ?_
    have a := UInt64.le_iff_toNat_le.mp h1
    have b := UInt64.le_iff_toNat_le.mp h2
    simp at a b
    have e : s = (s.toNat).toUInt64 := by simp
    rcases (show s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 ∨ s.toNat = 4 by omega) with
      h | h | h | h <;> rw [h] at e <;> subst e <;> simp

theorem straightIn_table :
    (bits.all fun a => bits.all fun b => bits.all fun c => bits.all fun d => bits.all fun e =>
      bits.all fun f => decide (
        (straightIn a b c d e f = 1 ↔ StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
          (straightIn a b c d e f = 2 ↔
            ¬StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)))) = true := by
  decide +kernel

/-- 135.225(i). -/
theorem straightIn_spec (a b c d e f : UInt64) :
    (¬(a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) → straightIn a b c d e f = 0) ∧
    (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 →
      (straightIn a b c d e f = 1 ↔ StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
      (straightIn a b c d e f = 2 ↔
        ¬StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1))) := by
  have ok : (bitOk a && bitOk b && bitOk c && bitOk d && bitOk e && bitOk f) = true ↔
      (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) := by simp [bitOk, and_assoc]
  constructor
  · intro h
    have z := Bool.eq_false_iff.mpr fun x => h (ok.mp x)
    simp only [straightIn, z, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have t := straightIn_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2) _ (mem_bits h3) _ (mem_bits h4) _ (mem_bits h5) _
      (mem_bits h6)

theorem takeoff135_table :
    (bits.all fun p => bits.all fun m => bits.all fun a => bits.all fun b => bits.all fun c =>
      bits.all fun d => bits.all fun e => bits.all fun f => decide (
        (takeoff135 p m a b c d e f = 1 ↔
          Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
        (takeoff135 p m a b c d e f = 2 ↔
          ¬Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)))) =
      true := by
  decide +kernel

/-- 135.225(g) and (h) with the alternative of (i). -/
theorem takeoff135_spec (p m a b c d e f : UInt64) :
    (¬(p ≤ 1 ∧ m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) →
      takeoff135 p m a b c d e f = 0) ∧
    (p ≤ 1 ∧ m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 →
      (takeoff135 p m a b c d e f = 1 ↔
        Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
      (takeoff135 p m a b c d e f = 2 ↔
        ¬Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1))) := by
  have ok : (bitOk p && bitOk m && bitOk a && bitOk b && bitOk c && bitOk d && bitOk e &&
      bitOk f) = true ↔ (p ≤ 1 ∧ m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) := by
    simp [bitOk, and_assoc]
  constructor
  · intro h
    have z := Bool.eq_false_iff.mpr fun x => h (ok.mp x)
    simp only [takeoff135, z, Bool.not_false, ↓reduceIte]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have t := takeoff135_table
    simp only [List.all_eq_true, decide_eq_true_eq] at t
    exact t _ (mem_bits h1) _ (mem_bits h2) _ (mem_bits h3) _ (mem_bits h4) _ (mem_bits h5) _
      (mem_bits h6) _ (mem_bits h7) _ (mem_bits h8)

#print axioms scope_spec
#print axioms minima_spec
#print axioms departure_spec
#print axioms obstacle_spec
#print axioms conversion_spec
#print axioms rvrRow_spec
#print axioms visibility_spec
#print axioms weather121_spec
#print axioms weather125_spec
#print axioms source_spec
#print axioms straightIn_spec
#print axioms takeoff135_spec

end Demos.ATC.TakeoffWeather
