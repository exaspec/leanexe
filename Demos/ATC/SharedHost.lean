module

public import Demos.ATC.Shared

@[expose] public section

/-! A host keeps one word per episode and four words per physical strip.
An invocation supplies the identity and table fields for one request. -/

namespace Demos.ATC.Shared

open Demos.ATC.Stream (Fields pack)

structure Invocation where
  site : UInt64
  active : UInt64
  plan : Fields
  episode : UInt64
  message : Stream.Message

def Invocation.request (i : Invocation) : Authority.Request UInt64 :=
  ⟨i.episode, decode i.message.op i.message.condition i.message.fields⟩

def Invocation.Bound (i : Invocation) (c : Authority.Setup UInt64) : Prop :=
  c.plan i.episode = i.plan.plan ∧ i.plan.Table c.field i.site i.active

def hostRunway (p w : Fields) (op condition : UInt64) : Runway :=
  if op = 8 ∧ condition ≤ 1 then w.runway
  else if op = 10 ∨ op = 11 then w.departure.runway
  else p.runway

def Invocation.strip (i : Invocation) : Runway :=
  hostRunway i.plan i.message.fields i.message.op i.message.condition

structure Storage where
  state : UInt64 → UInt64
  slot : Runway → Slot

def Storage.empty : Storage := ⟨fun _ => 0, fun _ => Slot.free⟩

def Storage.save (m : Storage) (i : Invocation) (out : UInt64 × UInt64 × Slot) : Storage :=
  ⟨fun e => if e = i.episode then out.1 else m.state e,
   fun r => if r = i.strip then out.2.2 else m.slot r⟩

structure Storage.Represents (m : Storage) (s : Authority.Book UInt64) : Prop where
  states : ∀ e, m.state e = pack (s.states e)
  slots : ∀ r, (m.slot r).read = some (s.slots r)

theorem Storage.empty_represents : Storage.empty.Represents Authority.empty :=
  ⟨fun _ => rfl, fun _ => Slot.read_free⟩

variable {c : Authority.Setup UInt64} {m : Storage} {s : Authority.Book UInt64}
  {i : Invocation}

theorem Invocation.selected (bound : i.Bound c) : select c i.request = i.strip :=
  select_eq bound.1

theorem Storage.Represents.load (rep : m.Represents s) (bound : i.Bound c) :
    Represented c s i.request i.site i.active i.plan (m.state i.episode) (m.slot i.strip) :=
  ⟨bound.1, bound.2, rep.states _, by rw [Invocation.selected bound]; exact rep.slots _⟩

theorem Storage.Represents.preserve (rep : m.Represents s) (bound : i.Bound c)
    {out : UInt64 × UInt64 × Slot} (ok : Agrees c s i.request out) :
    (m.save i out).Represents (Authority.advance c s i.request) := by
  constructor
  · intro e
    by_cases he : e = i.episode
    · subst e
      simp only [save]
      exact ok.state
    · simp only [save, ite_eq_right he, ok.episodes e he, rep.states]
  · intro r
    have selected := Invocation.selected bound
    by_cases hr : r = i.strip
    · subst r
      simpa [save, selected] using ok.slot
    · have other : r ≠ select c i.request := by rw [selected]; exact hr
      simp only [save, ite_eq_right hr, ok.runways r other, rep.slots]

end Demos.ATC.Shared
