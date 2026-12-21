module

public import Demos.ATC.Lighting

@[expose] public section

namespace Demos.ATC.Lighting

theorem emergency_exact (known action : UInt64) :
    Assessment.Reply (known ≤ 1 ∧ action ≤ 1)
      (Emergency (known = 1) (action = 1))
      (emergency known action) := by
  unfold emergency Emergency
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem missing_exact (start eta finish fuel found located uninterrupted : UInt64) :
    Assessment.Reply (found ≤ 1 ∧ uninterrupted ≤ 1)
      (Missing start.toNat eta.toNat finish.toNat fuel.toNat (found = 1) located.toNat (uninterrupted =
        1))
      (missing start eta finish fuel found located uninterrupted) := by
  unfold missing Missing
  apply Assessment.evaluate
  intro hv
  have delay (x y : UInt64) : (x ≤ y ∧ 30 ≤ y - x) ↔ x.toNat + 30 ≤ y.toNat := by
    by_cases h : x ≤ y
    · simp only [h, true_and, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]
      simp
      omega
    · exact iff_of_false (fun p => h p.1)
        (fun p => h (UInt64.le_iff_toNat_le.mpr (by omega)))
  rw [delay fuel finish]
  rw [← and_assoc (a := start ≤ eta), delay]
  simp only [UInt64.le_iff_toNat_le]
  rw [or_comm (a := fuel.toNat + 30 ≤ finish.toNat)]

theorem reil_exact (lit landed leftPattern finished operating : UInt64) :
    Assessment.Reply (lit ≤ 1 ∧ landed ≤ 1 ∧ leftPattern ≤ 1 ∧ finished ≤ 1 ∧ operating ≤ 1)
      (Reil (lit = 1) (landed = 1) (leftPattern = 1) (finished = 1) (operating = 1))
      (reil lit landed leftPattern finished operating) := by
  unfold reil Reil
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem slope_exact (inUse operating : UInt64) :
    Assessment.Reply (inUse ≤ 1 ∧ operating ≤ 1)
      (Slope (inUse = 1) (operating = 1))
      (slope inUse operating) := by
  unfold slope Slope
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem approach_exact (night landing toServed approachMade ceiling vis requested judged contrary
        operating : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ landing ≤ 1 ∧ toServed ≤ 1 ∧ approachMade ≤ 1 ∧ requested ≤ 1 ∧ judged
        ≤ 1 ∧ contrary ≤ 1 ∧ operating ≤ 1)
      (Approach (night = 1) (landing = 1) (toServed = 1) (approachMade = 1) ceiling.toNat vis.toNat
        (requested = 1) (judged = 1) (contrary = 1) (operating = 1))
      (approach night landing toServed approachMade ceiling vis requested judged contrary operating) :=
        by
  unfold approach Approach
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem flash_exact (vis instrument requested judged contrary approachOn operating : UInt64) :
    Assessment.Reply (instrument ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ approachOn ≤ 1 ∧
        operating ≤ 1)
      (Flash vis.toNat (instrument = 1) (requested = 1) (judged = 1) (contrary = 1) (approachOn = 1)
        (operating = 1))
      (flash vis instrument requested judged contrary approachOn operating) := by
  unfold flash Flash
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem changeover_exact (vis hasRvr rvr requested judged contrary alsf ssalr : UInt64) :
    Assessment.Reply (hasRvr ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ alsf ≤ 1 ∧ ssalr ≤ 1)
      (Changeover vis.toNat (hasRvr = 1) rvr.toNat (requested = 1) (judged = 1) (contrary = 1) (alsf = 1)
        (ssalr = 1))
      (changeover vis hasRvr rvr requested judged contrary alsf ssalr) := by
  unfold changeover Changeover
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem edge_exact (night vis due ended operating : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ due ≤ 1 ∧ ended ≤ 1 ∧ operating ≤ 1)
      (Edge (night = 1) vis.toNat (due = 1) (ended = 1) (operating = 1))
      (edge night vis due ended operating) := by
  unfold edge Edge
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem closure_exact (notam flight unaffected : UInt64) :
    Assessment.Reply (notam ≤ 1 ∧ flight ≤ 1 ∧ unaffected ≤ 1)
      (Closure (notam = 1) (flight = 1) (unaffected = 1))
      (closure notam flight unaffected) := by
  unfold closure Closure
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem edgeChange_exact (directive necessary requested adverse : UInt64) :
    Assessment.Reply (directive ≤ 1 ∧ necessary ≤ 1 ∧ requested ≤ 1 ∧ adverse ≤ 1)
      (EdgeChange (directive = 1) (necessary = 1) (requested = 1) (adverse = 1))
      (edgeChange directive necessary requested adverse) := by
  unfold edgeChange EdgeChange
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem inform_exact (possible told advance : UInt64) :
    Assessment.Reply (possible ≤ 1 ∧ told ≤ 1 ∧ advance ≤ 1)
      (Inform (possible = 1) (told = 1) (advance = 1))
      (inform possible told advance) := by
  unfold inform Inform
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem turnoff_exact (arrival taxiway beyond directive requested operating : UInt64) :
    Assessment.Reply (arrival ≤ 1 ∧ taxiway ≤ 1 ∧ beyond ≤ 1 ∧ directive ≤ 1 ∧ requested ≤ 1 ∧ operating
        ≤ 1)
      (Turnoff (arrival = 1) (taxiway = 1) (beyond = 1) (directive = 1) (requested = 1) (operating = 1))
      (turnoff arrival taxiway beyond directive requested operating) := by
  unfold turnoff Turnoff
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem fixed_exact (beacon night below operating : UInt64) :
    Assessment.Reply (beacon ≤ 1 ∧ night ≤ 1 ∧ below ≤ 1 ∧ operating ≤ 1)
      (Fixed (beacon = 1) (night = 1) (below = 1) (operating = 1))
      (fixed beacon night below operating) := by
  unfold fixed Fixed
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Lighting
