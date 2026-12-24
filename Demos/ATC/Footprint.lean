module

public import Demos.ATC.Passage

@[expose] public section

/-! Project a footprint and a boundary onto an axis increasing toward the
desired side.  Each direction uses its own projection.  A crossing or exit
uses the runway edge and the full trailing extent.  An approach uses the
holding position and the extent nearest the runway. -/

namespace Demos.ATC.Footprint

structure Bounds where
  lo : UInt64
  hi : UInt64
  lineLo : UInt64
  lineHi : UInt64
  reachLo : UInt64
  reachHi : UInt64
  age : UInt64
  speed : UInt64
  deriving Repr

def Bounds.Fits (b : Bounds) : Prop :=
  b.lo ≤ 4294967295 ∧ b.hi ≤ 4294967295 ∧
  b.lineLo ≤ 4294967295 ∧ b.lineHi ≤ 4294967295 ∧
  b.reachLo ≤ 4294967295 ∧ b.reachHi ≤ 4294967295 ∧
  b.age ≤ 4294967295 ∧ b.speed ≤ 4294967295

def Bounds.Ordered (b : Bounds) : Prop :=
  b.lo ≤ b.hi ∧ b.lineLo ≤ b.lineHi ∧ b.reachLo ≤ b.reachHi

structure Position where
  station : Rat
  line : Rat
  reach : Rat
  age : Rat
  displacement : Rat

def Position.Beyond (p : Position) : Prop :=
  p.line + p.reach < p.station + p.displacement

structure Possible (b : Bounds) (p : Position) : Prop where
  measurement : b.lo.toNat ≤ p.station ∧ p.station ≤ b.hi.toNat
  boundary : b.lineLo.toNat ≤ p.line ∧ p.line ≤ b.lineHi.toNat
  footprint : b.reachLo.toNat ≤ p.reach ∧ p.reach ≤ b.reachHi.toNat
  age : 0 ≤ p.age ∧ p.age ≤ b.age.toNat
  motion : -(p.age * b.speed.toNat) ≤ p.displacement ∧ p.displacement ≤ p.age * b.speed.toNat

def worst (b : Bounds) : Position :=
  ⟨b.lo.toNat, b.lineHi.toNat, b.reachHi.toNat, b.age.toNat,
    -(b.age.toNat * (b.speed.toNat : Rat))⟩

def best (b : Bounds) : Position :=
  ⟨b.hi.toNat, b.lineLo.toNat, b.reachLo.toNat, b.age.toNat,
    b.age.toNat * (b.speed.toNat : Rat)⟩

theorem extremes {b : Bounds} (ok : b.Ordered) :
    Possible b (worst b) ∧ Possible b (best b) := by
  simp only [Bounds.Ordered, UInt64.le_iff_toNat_le] at ok
  have pos : (0 : Rat) ≤ b.age.toNat * (b.speed.toNat : Rat) := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  constructor <;> constructor <;>
    simp [worst, best, Rat.natCast_le_natCast] <;> grind

theorem inhabited_iff (b : Bounds) : (∃ p, Possible b p) ↔ b.Ordered := by
  constructor
  · rintro ⟨p, h⟩
    simp only [Bounds.Ordered, UInt64.le_iff_toNat_le, ← Rat.natCast_le_natCast]
    exact ⟨Rat.le_trans h.measurement.1 h.measurement.2,
      Rat.le_trans h.boundary.1 h.boundary.2, Rat.le_trans h.footprint.1 h.footprint.2⟩
  · exact fun ok => ⟨_, (extremes ok).1⟩

theorem between {b : Bounds} {p : Position} (h : Possible b p) :
    ((worst b).Beyond → p.Beyond) ∧ (p.Beyond → (best b).Beyond) := by
  have limit := Rat.mul_le_mul_of_nonneg_right h.age.2 (show (0 : Rat) ≤ b.speed.toNat by grind)
  obtain ⟨_, _, _, _, _⟩ := h
  simp only [Position.Beyond, worst, best]
  grind

/-- With the direction and displacement of a passage track, the two
notions of a trailing point beyond the boundary coincide. -/
theorem passage (x : Track) :
    (Position.mk (x.station 0) x.crossing x.aft x.age
      (x.station x.age - x.station 0)).Beyond ↔ x.Beyond := by
  unfold Position.Beyond Track.Beyond
  simp
  grind

/-- Output 1 for every possible position beyond, 2 for none beyond, 4 for
both possibilities, 5 for an empty box, and 0 for an out-of-range input. -/
def footprint (lo hi lineLo lineHi reachLo reachHi age speed : UInt64) : UInt64 :=
  if lo ≤ 4294967295 && hi ≤ 4294967295 && lineLo ≤ 4294967295 && lineHi ≤ 4294967295 &&
      reachLo ≤ 4294967295 && reachHi ≤ 4294967295 && age ≤ 4294967295 && speed ≤ 4294967295 then
    if lo ≤ hi && lineLo ≤ lineHi && reachLo ≤ reachHi then
      let drift := age * speed
      if lineHi + reachHi + drift < lo then 1
      else if hi + drift ≤ lineLo + reachLo then 2 else 4
    else 5
  else 0

def assess (b : Bounds) : UInt64 :=
  footprint b.lo b.hi b.lineLo b.lineHi b.reachLo b.reachHi b.age b.speed

theorem sum_exact (x y a v : UInt64)
    (hx : x ≤ 4294967295) (hy : y ≤ 4294967295)
    (ha : a ≤ 4294967295) (hv : v ≤ 4294967295) :
    (x + y + a * v).toNat = x.toNat + y.toNat + a.toNat * v.toNat ∧
    (x + y).toNat = x.toNat + y.toNat ∧
    (x + a * v).toNat = x.toNat + a.toNat * v.toNat := by
  simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat] at hx hy ha hv
  have mul := Nat.mul_le_mul ha hv
  simp only [UInt64.toNat_add, UInt64.toNat_mul]
  rw [Nat.mod_eq_of_lt (show x.toNat + y.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat * v.toNat < 2 ^ 64 by omega)]
  exact ⟨Nat.mod_eq_of_lt (by omega), rfl, Nat.mod_eq_of_lt (by omega)⟩

theorem word_tests {b : Bounds} (fits : b.Fits) :
    (b.lineHi + b.reachHi + b.age * b.speed < b.lo ↔ (worst b).Beyond) ∧
    (b.hi + b.age * b.speed ≤ b.lineLo + b.reachLo ↔ ¬(best b).Beyond) := by
  obtain ⟨lo, hi, l, u, p, q, a, v⟩ := fits
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    (sum_exact _ _ _ _ u q a v).1, (sum_exact _ _ _ _ hi lo a v).2.2,
    (sum_exact _ _ _ _ l p a v).2.1, ← Rat.natCast_lt_natCast, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_add, Rat.natCast_mul, Position.Beyond, worst, best]
  grind

open Classical in
theorem assess_iff (b : Bounds) :
    (assess b = 0 ↔ ¬b.Fits) ∧
    (assess b = 5 ↔ b.Fits ∧ ¬∃ p, Possible b p) ∧
    (assess b = 1 ↔ b.Fits ∧ (∃ p, Possible b p) ∧ ∀ p, Possible b p → p.Beyond) ∧
    (assess b = 2 ↔ b.Fits ∧ (∃ p, Possible b p) ∧ ∀ p, Possible b p → ¬p.Beyond) ∧
    (assess b = 4 ↔ b.Fits ∧ (∃ p, Possible b p ∧ p.Beyond) ∧
      ∃ p, Possible b p ∧ ¬p.Beyond) := by
  have machine : assess b =
      if b.Fits then
        if b.Ordered then
          if (worst b).Beyond then 1 else if ¬(best b).Beyond then 2 else 4
        else 5
      else 0 := by
    unfold assess footprint
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases fits : b.Fits
    · rw [ite_eq_left_of_eq_true _ _ (eq_true fits)]
      have t := word_tests fits
      unfold Bounds.Fits at fits
      unfold Bounds.Ordered
      grind
    rw [ite_eq_right_of_eq_false _ _ (eq_false fits)]
    unfold Bounds.Fits at fits
    grind
  rw [machine, inhabited_iff]
  by_cases ok : b.Ordered
  · have ⟨hw,hb⟩ := extremes ok
    have all : (∀ p, Possible b p → p.Beyond) ↔ (worst b).Beyond :=
      ⟨fun h => h _ hw, fun t p h => (between h).1 t⟩
    have none : (∀ p, Possible b p → ¬p.Beyond) ↔ ¬(best b).Beyond :=
      ⟨fun h => h _ hb, fun t _ h u => t ((between h).2 u)⟩
    have pos : (∃ p, Possible b p ∧ p.Beyond) ↔ (best b).Beyond :=
      ⟨fun ⟨_,h,t⟩ => (between h).2 t, fun t => ⟨_,hb,t⟩⟩
    have neg : (∃ p, Possible b p ∧ ¬p.Beyond) ↔ ¬(worst b).Beyond :=
      ⟨fun ⟨_,h,t⟩ u => t ((between h).1 u), fun t => ⟨_,hw,t⟩⟩
    rw [all, none, pos, neg]
    have order := (between hb).1
    grind
  have empty := mt (inhabited_iff b).mp ok
  grind

end Demos.ATC.Footprint
