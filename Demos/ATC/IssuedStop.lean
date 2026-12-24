module

public import Demos.ATC.StopRelease
public import Demos.ATC.IssuedWords

@[expose] public section

namespace Demos.ATC.Issued

def closeStop (key before after tag episode aircraft operation : UInt64) : UInt64 :=
  if tag = 1 ∧ episode = key ∧ aircraft = 0 ∧ operation = 0 ∧ before = 1 ∧ after = 0
  then 1 else 0

theorem closeStop_retire (key before after : UInt64) (x : Shared.Slot) :
    closeStop key before after x.tag x.episode x.aircraft x.operation =
      if retire key before after x then 1 else 0 := by
  simp [closeStop, retire, and_assoc]

def dueAt (v : Visit UInt64) (h : List (Event UInt64)) : UInt64 :=
  unresolved (pack (replay v h))

theorem closeStop_history (s : Authority.Book UInt64) (v : Visit UInt64)
    (h : List (Event UInt64)) (x : Shared.Slot) (stored : x.read = some (s.slots v.runway)) :
    closeStop v.key (dueAt v h) (dueAt v (h ++ [⟨v, .stopReport⟩]))
      x.tag x.episode x.aircraft x.operation = 1 ↔
        s.slots v.runway = some (.crossing v.key) ∧ StopReady v h := by
  rw [closeStop_retire]
  refine Iff.trans ?_ (retire_iff s v h (dueAt v h) (dueAt v (h ++ [⟨v, .stopReport⟩])) x stored ?_ ?_)
  · split <;> simp_all
  · simp [dueAt, unresolved_replay]
  · simp [dueAt, unresolved_replay]

end Demos.ATC.Issued
