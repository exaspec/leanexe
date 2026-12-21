module

public import Demos.ATC.Footprint

@[expose] public section

namespace Demos.ATC.Footprint

structure Clock where
  mLo : UInt64
  mHi : UInt64
  rLo : UInt64
  rHi : UInt64
  now : UInt64
  lifetime : UInt64
  deriving Repr

def Timed (c : Clock) (measured received : Nat) : Prop :=
  c.mLo.toNat ≤ measured ∧ measured ≤ c.mHi.toNat ∧
  c.rLo.toNat ≤ received ∧ received ≤ c.rHi.toNat ∧ measured ≤ received

def Ready (c : Clock) : Prop :=
  ∀ m r, Timed c m r → r ≤ c.now.toNat ∧ c.now.toNat - m ≤ c.lifetime.toNat

def Stale (c : Clock) : Prop :=
  ∀ m r, Timed c m r → r ≤ c.now.toNat ∧ c.lifetime.toNat < c.now.toNat - m

def Future (c : Clock) : Prop := ∀ m r, Timed c m r → c.now.toNat < r

def Clock.Ordered (c : Clock) : Prop :=
  c.mLo ≤ c.mHi ∧ c.rLo ≤ c.rHi ∧ c.mLo ≤ c.rHi

theorem timed_iff (c : Clock) : (∃ m r, Timed c m r) ↔ c.Ordered := by
  simp only [Clock.Ordered, Timed, UInt64.le_iff_toNat_le]
  exact ⟨fun ⟨m,r,h⟩ => by omega, fun h => ⟨c.mLo.toNat,c.rHi.toNat,by omega⟩⟩

theorem ready_iff {c : Clock} (valid : c.Ordered) :
    Ready c ↔ c.rHi ≤ c.now ∧ c.now.toNat - c.mLo.toNat ≤ c.lifetime.toNat := by
  simp only [Ready, Timed, Clock.Ordered, UInt64.le_iff_toNat_le] at *
  exact ⟨fun h => h _ _ (show c.mLo.toNat ≤ c.mLo.toNat ∧ _ from
    ⟨Nat.le_refl _, valid.1, valid.2.1, Nat.le_refl _, valid.2.2⟩), fun h m r t => by omega⟩

theorem stale_iff {c : Clock} (valid : c.Ordered) :
    Stale c ↔ c.rHi ≤ c.now ∧
      c.lifetime.toNat < c.now.toNat - min c.mHi.toNat c.rHi.toNat := by
  simp only [Stale, Timed, Clock.Ordered, UInt64.le_iff_toNat_le] at *
  exact ⟨fun h => h (min c.mHi.toNat c.rHi.toNat) c.rHi.toNat (by omega),
    fun h m r t => by omega⟩

theorem future_iff {c : Clock} (valid : c.Ordered) :
    Future c ↔ c.now < c.rLo ∨ c.now < c.mLo := by
  simp only [Future, Timed, Clock.Ordered, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
  refine ⟨fun h => ?_, fun h m r t => by omega⟩
  have := h c.mLo.toNat (max c.mLo.toNat c.rLo.toNat) (by omega)
  omega

/-- The age word is usable only with code 1.  A clock value and its
receipt use the same origin.  The validity interval includes its endpoint. -/
def sampleAge (mLo mHi rLo rHi now lifetime : UInt64) : UInt64 × UInt64 :=
  if mLo > mHi || rLo > rHi || mLo > rHi then (5, 0)
  else if now < rLo || now < mLo then (3, 0)
  else if now < rHi then (4, 0)
  else if now - mLo ≤ lifetime then (1, now - mLo)
  else if lifetime < now - (if mHi < rHi then mHi else rHi) then (2, 0)
  else (4, 0)

def clock (c : Clock) : UInt64 × UInt64 :=
  sampleAge c.mLo c.mHi c.rLo c.rHi c.now c.lifetime

def Grades (c : Clock) (v : UInt64 × UInt64) : Prop :=
  let possible := ∃ m r, Timed c m r
  (v.1 = 5 ↔ ¬possible) ∧ (v.1 = 3 ↔ possible ∧ Future c) ∧
  (v.1 = 2 ↔ possible ∧ Stale c) ∧ (v.1 = 1 ↔ possible ∧ Ready c) ∧
  (v.1 = 4 ↔ possible ∧ ¬Future c ∧ ¬Stale c ∧ ¬Ready c) ∧
  (v.1 = 1 → v.2.toNat = c.now.toNat - c.mLo.toNat ∧
    ∀ m r, Timed c m r → c.now.toNat - m ≤ v.2.toNat)

theorem clock_exact (c : Clock) : Grades c (clock c) := by
  unfold Grades
  dsimp only
  rw [timed_iff]
  unfold clock sampleAge
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases ok : c.Ordered
  · rw [ready_iff ok, stale_iff ok, future_iff ok]
    simp only [Clock.Ordered, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, gt_iff_lt,
      Timed] at *
    split
    · omega
    split
    · simp only [UInt64.reduceToNat]
      grind
    split
    · grind
    have first : c.mLo ≤ c.now := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ first]
    split
    · grind
    split
    · rw [UInt64.toNat_sub_of_le _ _ (show c.mHi ≤ c.now from
        UInt64.le_iff_toNat_le.mpr (by omega))]
      split <;> grind
    · rw [UInt64.toNat_sub_of_le _ _ (show c.rHi ≤ c.now from
        UInt64.le_iff_toNat_le.mpr (by omega))]
      split <;> grind
  have bad : c.mLo > c.mHi ∨ c.rLo > c.rHi ∨ c.mLo > c.rHi := by
    simp only [Clock.Ordered, gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    omega
  simp [ok, or_assoc, bad]

end Demos.ATC.Footprint
