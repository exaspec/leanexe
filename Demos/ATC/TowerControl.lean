module

public import Demos.ATC.TowerHost
public import Demos.ATC.Transfer

@[expose] public section

namespace Demos.ATC.Tower.Handover

open Demos.ATC.Transfer

/-- Every row describes a possible account of the same proposed transfer from the same station.
The host retains the last confirmed station until it resolves any uncertainty about this exchange. -/
def outcome (s : Station) (src dst : UInt64) (rows : List UInt64) : Tower.Transfer :=
  if rows.isEmpty || !(rows.all fun w => decide (w < 16384)) then .uncertain
  else if rows.all fun w => (Demos.ATC.Transfer.reply s ⟨1, src, dst, w⟩).2.2 == 1 then .effective
  else if rows.any fun w => (Demos.ATC.Transfer.reply s ⟨1, src, dst, w⟩).2.2 == 1 then .uncertain
  else .declined

def Evidence (rows : List UInt64) : Prop := rows ≠ [] ∧ ∀ w ∈ rows, w < 16384

theorem outcomes (s : Station) (src dst : UInt64) (rows : List UInt64) :
    (outcome s src dst rows = .effective ↔
      Evidence rows ∧ ∀ w ∈ rows, Allows s ⟨1, src, dst, w⟩) ∧
    (outcome s src dst rows = .declined ↔
      Evidence rows ∧ ∀ w ∈ rows, ¬ Allows s ⟨1, src, dst, w⟩) := by
  have usable : (rows.isEmpty || !(rows.all fun w => decide (w < 16384))) = false ↔
      Evidence rows := by
    simp [Evidence]
  have unanimous :
      (rows.all fun w => (Demos.ATC.Transfer.reply s ⟨1, src, dst, w⟩).2.2 == 1) = true ↔
      ∀ w ∈ rows, Allows s ⟨1, src, dst, w⟩ := by
    simp only [List.all_eq_true, beq_iff_eq, reply_iff]
  have someYes :
      (rows.any fun w => (Demos.ATC.Transfer.reply s ⟨1, src, dst, w⟩).2.2 == 1) = true ↔
      ∃ w ∈ rows, Allows s ⟨1, src, dst, w⟩ := by
    simp only [List.any_eq_true, beq_iff_eq, reply_iff]
  have witness (e : Evidence rows) : ∃ w, w ∈ rows := List.exists_mem_of_ne_nil _ e.1
  unfold outcome
  grind only

open Demos.ATC.Issued

theorem transfer {κ : Type} (h : List (Event κ)) (v : Visit κ)
    (s : Station) (src dst : UInt64) (rows : List UInt64) :
    let d := outcome s src dst rows
    let next := h ++ [.transfer v (position dst) d]
    (Evidence rows → (∀ w ∈ rows, Allows s ⟨1, src, dst, w⟩) →
      ∀ p, Controls next v p ↔ p = position dst) ∧
    (d = .uncertain → Disputed next ∧ ¬ Recovered next ∧ ∀ p, ¬ Controls next v p) ∧
    ¬ Responsible next v := by
  dsimp only
  have t := transfer_control h v (position dst)
  refine ⟨fun e a => ?_, fun u => ?_, transfer_withdraws_responsibility _ _ _ _⟩
  · rw [((outcomes s src dst rows).1.mpr ⟨e, a⟩)]
    exact t.1
  · rw [u]
    exact ⟨⟨v, .inr t.2.2.1⟩, disputed_withholds ⟨v, .inr t.2.2.1⟩, t.2.2.2⟩

/-- A final refusal settles the uncertainty about this transfer.  It leaves the last
effective assignment intact, or the issuing position if there was no such assignment. -/
theorem refusal {κ : Type} (h : List (Event κ)) (v : Visit κ) (p : Position)
    (s : Station) (src dst : UInt64) (rows : List UInt64) (usable : Evidence rows)
    (none : ∀ w ∈ rows, ¬ Allows s ⟨1, src, dst, w⟩) :
    Controls (h ++ [.transfer v (position dst) (outcome s src dst rows)]) v p ↔
      LatestEffective h v p ∨ ((∀ e ∈ h, ¬ EffectiveOf v e) ∧ p = v.movement.issuer) := by
  rw [(outcomes s src dst rows).2.mpr ⟨usable, none⟩, controls_iff_latest, uncertain_concat,
    latestEffective_concat, forall_concat]
  simp [TransferOf, EffectiveOf]

theorem examples :
    outcome ⟨2, 3⟩ 2 3 [3097, 3102] = .effective ∧
    outcome ⟨2, 3⟩ 2 3 [25, 4121] = .uncertain ∧
    outcome ⟨2, 3⟩ 2 3 [25] = .declined ∧
    outcome ⟨2, 3⟩ 3 2 [3097] = .declined ∧
    outcome ⟨2, 3⟩ 2 3 [] = .uncertain ∧
    outcome ⟨2, 3⟩ 2 3 [16384] = .uncertain := by decide +kernel

end Demos.ATC.Tower.Handover
