module

public import Demos.ATC.Chronology

@[expose] public section

namespace Demos.ATC.Chronology

theorem possible_exact (earlier later strict : UInt64) :
    Assessment.Reply (strict ≤ 1)
      (Possible earlier.toNat later.toNat (strict = 1))
      (possible earlier later strict) := by
  unfold possible Possible
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl] at hv ⊢
  constructor
  · intro ok
    exact ⟨earlier.toNat, later.toNat, by omega⟩
  · rintro ⟨_, _, h⟩
    omega

theorem assignable_exact (floorTime lo hi distinct : UInt64) :
    Assessment.Reply (distinct ≤ 1)
      (Assignable floorTime.toNat lo.toNat hi.toNat (distinct = 1))
      (assignable floorTime lo hi distinct) := by
  unfold assignable Assignable
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢
  constructor
  · intro ok
    exact ⟨hi.toNat, by omega⟩
  · rintro ⟨_, h⟩
    omega

def Tested : List Window → Prop
  | [] => True
  | x :: xs => (∀ y ∈ x :: xs, possible x.lo y.hi 0 = 1) ∧ Tested xs

private theorem tested_from (xs : List Window) (b : Nat) :
    ((∀ y ∈ xs, b ≤ y.hi.toNat) ∧ Tested xs) ↔ Realized b xs := by
  induction xs generalizing b with
  | nil => simp [Tested, Realized]
  | cons x xs ih =>
    have works (a z : UInt64) : possible a z 0 = 1 ↔ a.toNat ≤ z.toNat := by
      simp [possible, UInt64.le_iff_toNat_le]
    simp only [Tested, Realized, List.forall_mem_cons, works]
    constructor
    · rintro ⟨⟨hb, rest⟩, ⟨hx, other⟩, ok⟩
      refine ⟨max b x.lo.toNat, by omega, by omega, by omega, (ih _).mp ⟨?_, ok⟩⟩
      intro y hy
      have := rest y hy
      have := other y hy
      omega
    · rintro ⟨t, hb, hx, h, later⟩
      obtain ⟨all, ok⟩ := (ih _).mpr later
      exact ⟨⟨by omega, fun y hy => Nat.le_trans hb (all y hy)⟩,
        ⟨by omega, fun y hy => Nat.le_trans hx (all y hy)⟩, ok⟩

theorem tested_iff (xs : List Window) : Tested xs ↔ Realized 0 xs := by
  simpa using tested_from xs 0

example : ¬Tested [⟨7,8⟩, ⟨2,9⟩, ⟨3,5⟩] := by
  simp [Tested, possible]

example : Tested [⟨7,8⟩, ⟨2,9⟩, ⟨3,7⟩] := by
  simp [Tested, possible]

end Demos.ATC.Chronology
