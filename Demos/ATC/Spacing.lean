module

public import Demos.ATC.SpacingSpec

@[expose] public section

namespace Demos.ATC.Spacing

/-- Minimum in feet for a departing pair, or zero for a malformed category. -/
def srs (lead following : UInt64) : UInt64 :=
  if 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 then
    if lead = 3 ∨ following = 3 then 6000
    else if following = 2 then 4500 else 3000
  else 0

/-- Lead 0 denotes an arrival.  The other lead values and the following
category denote I, II and III.  A reply of 0 means malformed, 1 met, 2 failed. -/
def same (lead following feet airborne beyond turned landmarks rotor visual clear : UInt64) :
    UInt64 :=
  if lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ airborne ≤ 1 ∧ beyond ≤ 1 ∧ turned ≤ 1 ∧
      landmarks ≤ 1 ∧ rotor ≤ 1 ∧ visual ≤ 1 ∧ clear ≤ 1 then
    if lead = 0 then if clear = 1 then 1 else 2
    else if airborne = 1 ∧ (beyond = 1 ∨ turned = 1 ∨ landmarks = 1 ∧
        srs lead following ≤ feet ∨ rotor = 1 ∧ visual = 1) then 1 else 2
  else 0

/-- Which rule to use for a converging pair with intersecting flight paths.
1 selects 3-9-8, 2 selects 3-9-9(a), and 0 flags an invalid aid indicator. -/
def converge (first second aids : UInt64) : UInt64 :=
  if aids ≤ 1 then
    if aids = 0 ∧ (first ≤ 1000 ∨ second ≤ 1000) then 1 else 2
  else 0

def paths (method arrival departed past turning clear roll hold exit turningOff lahso
    willHold crossed : UInt64) : UInt64 :=
  if 1 ≤ method ∧ method ≤ 2 ∧ arrival ≤ 1 ∧ departed ≤ 1 ∧ past ≤ 1 ∧ turning ≤ 1 ∧
      clear ≤ 1 ∧ roll ≤ 1 ∧ hold ≤ 1 ∧ exit ≤ 1 ∧ turningOff ≤ 1 ∧ lahso ≤ 1 ∧
      willHold ≤ 1 ∧ crossed ≤ 1 then
    if method = 1 then
      if arrival = 1 then
        if clear = 1 ∨ past = 1 ∨ lahso = 1 ∨ roll = 1 ∧ (hold = 1 ∨ exit = 1 ∨ turningOff = 1)
        then 1 else 2
      else if departed = 1 ∧ (past = 1 ∨ turning = 1) then 1 else 2
    else if arrival = 1 then
      if past = 1 ∨ crossed = 1 ∨ roll = 1 ∧ willHold = 1 then 1 else 2
    else if turning = 1 ∨ departed = 1 ∧ crossed = 1 then 1 else 2
  else 0

def sameView (lead following feet airborne beyond turned landmarks rotor visual clear : UInt64) :
    Same :=
  ⟨lead.toNat, following.toNat, feet.toNat, lead = 0, airborne = 1, beyond = 1, turned = 1,
    landmarks = 1, rotor = 1, visual = 1, clear = 1⟩

def pathView (arrival departed past turning clear roll hold exit turningOff lahso
    willHold crossed : UInt64) : Paths :=
  ⟨arrival = 1, departed = 1, past = 1, turning = 1, clear = 1, roll = 1,
    hold = 1, exit = 1, turningOff = 1, lahso = 1, willHold = 1, crossed = 1⟩

def Reply (valid test : Prop) (r : UInt64) : Prop :=
  (r = 0 ↔ ¬valid) ∧ (r = 1 ↔ valid ∧ test) ∧ (r = 2 ↔ valid ∧ ¬test)

theorem srs_iff (lead following : UInt64) (m : Nat) :
    Minimum lead.toNat following.toNat m ↔
      srs lead following ≠ 0 ∧ (srs lead following).toNat = m := by
  by_cases h : 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3
  · have cases (x : UInt64) (hx : 1 ≤ x) (hy : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by
      rw [UInt64.le_iff_toNat_le] at hx hy
      simp only [← UInt64.toNat_inj]
      simp at hx hy ⊢
      omega
    have hl := cases lead h.1 h.2.1
    have hf := cases following h.2.2.1 h.2.2.2
    rcases hl with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      simp [Minimum, srs, eq_comm]
  · rw [srs, ite_eq_right h]
    simp [UInt64.le_iff_toNat_le] at h
    simp only [Minimum, List.mem_cons, List.not_mem_nil, or_false, ne_eq, not_true_eq_false,
      false_and, iff_false]
    omega

theorem distance_iff {lead following : UInt64}
    (h : 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3) (feet : UInt64) :
    (∃ m, Minimum lead.toNat following.toNat m ∧
      ∀ d : Nat, feet.toNat ≤ d → m ≤ d) ↔ srs lead following ≤ feet := by
  have valid : srs lead following ≠ 0 := by
    rw [srs, ite_eq_left h]
    split <;> first | decide | (split <;> decide)
  rw [UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨m, hm, u⟩
    rw [((srs_iff _ _ _).mp hm).2]
    exact u _ (Nat.le_refl _)
  · intro hle
    exact ⟨_, (srs_iff _ _ _).mpr ⟨valid, rfl⟩, fun _ le => Nat.le_trans hle le⟩

end Demos.ATC.Spacing
