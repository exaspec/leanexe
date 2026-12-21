module

public import Demos.ATC.IssuedAuthority
public import Demos.ATC.Shared

@[expose] public section

/-! A stop report can end the grant for the same crossing.  The caller uses fresh episode
keys, binds each key to its immutable plan, and supplies the slot of that plan's strip.
The episode keeps its issuance record.  A later attempt needs a new key. -/

namespace Demos.ATC.Issued

def StopReady {ι : Type} [DecidableEq ι] (v : Visit ι) (h : List (Event ι)) : Prop :=
  Open h v ∧ Event.mk v .entered ∉ h ∧
    List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩] (since v h)

private theorem stopped_iff (s : Flags) :
    (s.unresolved = true ∧ (next s .stopReport).unresolved = false) ↔
      s.unresolved = true ∧ s.entered ≠ true ∧ s.stopped = true := by
  obtain ⟨o, e, _, c, _, _, s, r⟩ := s
  cases e <;> cases s <;> cases r <;> simp [Flags.unresolved, next]

theorem stop_iff {ι : Type} [DecidableEq ι] (v : Visit ι) (h : List (Event ι)) :
    (Open h v ∧ ¬ Open (h ++ [⟨v, .stopReport⟩]) v) ↔ StopReady v h := by
  have rep := replay_represents v h
  rw [StopReady, ← unresolved_iff, ← unresolved_iff, replay_concat, ite_eq_left rfl,
    Bool.not_eq_true, stopped_iff, ne_eq, rep.entered, rep.stopped]

def retire (key before after : UInt64) (slot : Shared.Slot) : Bool :=
  slot.tag == 1 && slot.episode == key && slot.aircraft == 0 && slot.operation == 0 &&
    before == 1 && after == 0

theorem crossing_slot (x : Shared.Slot) (key : UInt64) :
    x.read = some (some (.crossing key)) ↔
      x.tag = 1 ∧ x.episode = key ∧ x.aircraft = 0 ∧ x.operation = 0 := by
  by_cases t : x.tag = 1
  · simp [Shared.Slot.read, t]
    exact and_comm
  · simp [Shared.Slot.read, t]
    split <;> simp

theorem retire_iff (s : Authority.Book UInt64) (v : Visit UInt64) (h : List (Event UInt64))
    (before after : UInt64) (slot : Shared.Slot)
    (stored : slot.read = some (s.slots v.runway))
    (was : before = 1 ↔ Open h v)
    (now : after = 0 ↔ ¬ Open (h ++ [⟨v, .stopReport⟩]) v) :
    retire v.key before after slot = true ↔
      s.slots v.runway = some (.crossing v.key) ∧ StopReady v h := by
  have own := crossing_slot slot v.key
  rw [stored, Option.some.injEq] at own
  simp only [retire, Bool.and_eq_true, beq_iff_eq, was, now, own, ← stop_iff, and_assoc]

open Authority in
def onStop (s : Book UInt64) (v : Visit UInt64) (before after : UInt64)
    (slot : Shared.Slot) : Book UInt64 :=
  if retire v.key before after slot then
    { s with slots := (Change.release v.runway (.crossing v.key)).write s.slots }
  else s

theorem stop_effect (s : Authority.Book UInt64) (v : Visit UInt64) (before after : UInt64)
    (slot : Shared.Slot) :
    let s' := onStop s v before after slot
    s'.states = s.states ∧
      (∀ r, r ≠ v.runway → s'.slots r = s.slots r) ∧
      s'.slots v.runway =
        if retire v.key before after slot then none else s.slots v.runway := by
  simp only [onStop]
  split <;> simp [Authority.Change.write]
  exact fun _ ne eq => (ne eq.symm).elim

open Authority in
theorem next_grant (c : Setup UInt64) (s : Book UInt64) (v : Visit UInt64)
    (before after : UInt64) (slot : Shared.Slot) (q : Request UInt64) {u : Owner UInt64}
    (grant : q.change c = .grant v.runway u) :
    Authority.answer c (onStop s v before after slot) q = .ok ↔
      localDecision c s q = .accept ∧
        (s.slots v.runway = none ∨ retire v.key before after slot = true) := by
  obtain ⟨states, _, result⟩ := stop_effect s v before after slot
  have same : localDecision c (onStop s v before after slot) q = localDecision c s q := by
    simp [localDecision, states]
  simp only [Authority.answer, same, grant, Change.enabled, result]
  by_cases ok : localDecision c s q = .accept <;>
    cases t : retire v.key before after slot <;> simp [ok]

end Demos.ATC.Issued
