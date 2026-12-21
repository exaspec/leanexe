module

public import Demos.ATC.Words

@[expose] public section

namespace Demos.ATC.Vortex

/-- The host supplies the operation and direction for each candidate clause.
Gap is zero on a common runway and positive between parallel centerlines.
Offset is the absolute difference between threshold stations in feet. -/
def Applies (p gap offset : Nat) (cross : Prop) : Prop :=
  (p = 1 ∧ gap < 2500) ∨
  (p = 2 ∧ (gap < 700 ∨ (700 ≤ gap ∧ cross))) ∨
  (p = 3 ∧ 2500 ≤ gap ∧ cross) ∨
  (p = 4 ∧ cross) ∨
  (p = 5 ∧ gap < 2500) ∨
  (p = 6 ∧ (gap < 700 ∨ (700 ≤ gap ∧ cross))) ∨
  (p = 7 ∧ gap = 0) ∨
  (p = 8 ∧ gap = 0) ∨
  (p = 9 ∧ (gap < 700 ∨ (700 ≤ gap ∧ cross))) ∨
  (p = 10 ∧ (gap = 0 ∨ (0 < gap ∧ gap < 2500 ∧ 500 ≤ offset))) ∨
  (p = 11 ∧ cross) ∨ (p = 12 ∧ cross) ∨ (p = 13 ∧ cross)

/-- JO 7110.65BB Change 3, in order: 3-9-6(f,g,h,i,j,k,m), 3-9-7(a1,a2,a3),
3-9-8(b4), 3-9-9(c), and 3-10-4(c).  This relation gives the time method
before exceptions.  The note to 3-9-7(a3) refers close parallel thresholds
with less than 500 feet of offset back to 3-9-6(f). -/
def Minimum (p : Nat) (lead following : WakeClass) (seconds : Nat) : Prop :=
  (p ∈ [1, 3] ∧ lead ≠ .E ∧ FAA.WakeInterval lead following seconds) ∨
  (p = 2 ∧ lead = .E ∧ following = .I ∧ seconds = 120) ∨
  (p ∈ [4, 11, 12, 13] ∧ FAA.WakeInterval lead following seconds) ∨
  (p ∈ [5, 10] ∧ lead ≠ .E ∧ ∃ n, FAA.WakeInterval lead following n ∧ seconds = n + 60) ∨
  (p ∈ [6, 9] ∧ lead = .E ∧ following = .I ∧ seconds = 180) ∨
  (p = 7 ∧ lead ∈ [.F, .G] ∧ following = .I ∧ seconds = 180) ∨
  (p = 8 ∧ lead ∈ [.F, .G, .H] ∧ following = .I ∧ seconds = 180)

def World (s₀ s₁ t₀ t₁ : UInt64) (s t : Rat) : Prop :=
  (s₀.toNat : Rat) ≤ s ∧ s ≤ s₁.toNat ∧ (t₀.toNat : Rat) ≤ t ∧ t ≤ t₁.toNat

def Timing (s₀ s₁ t₀ t₁ d r : UInt64) : Prop :=
  (r = 5 ↔ ¬∃ s t, World s₀ s₁ t₀ t₁ s t) ∧
  (r = 1 ↔ (∃ s t, World s₀ s₁ t₀ t₁ s t) ∧
    ∀ s t, World s₀ s₁ t₀ t₁ s t → s + d.toNat ≤ t) ∧
  (r = 2 ↔ (∃ s t, World s₀ s₁ t₀ t₁ s t) ∧
    ∀ s t, World s₀ s₁ t₀ t₁ s t → t < s + d.toNat) ∧
  (r = 4 ↔ (∃ s t, World s₀ s₁ t₀ t₁ s t ∧ s + d.toNat ≤ t) ∧
    ∃ s t, World s₀ s₁ t₀ t₁ s t ∧ t < s + d.toNat)

/-- For b3, successive includes the qualifying traffic pattern or same-runway
predecessor.  Pilot initiation excludes a request for takeoff alone. -/
def Exception (p choice : Nat) (lead following : WakeClass) (distance : Nat)
    (pilot suggested army sameDirection successive visual reducing : Prop) : Prop :=
  (p = 7 ∧ choice = 1 ∧ pilot ∧ ¬suggested) ∨
  (p ∈ [8, 9, 10] ∧ ¬(successive ∧ reducing) ∧
    ((p = 8 ∧ choice = 1 ∧ pilot ∧ ¬suggested) ∨
      (choice = 2 ∧ ¬army ∧ distance ≤ 500 ∧ sameDirection) ∨
      (choice = 3 ∧ lead ≠ .A ∧ following ≠ .A ∧ successive ∧ visual)))

end Demos.ATC.Vortex
