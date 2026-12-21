module

public import Demos.ATC.IssuedSpec

@[expose] public section

/-! The executable state of issued movements.  Each visit has eight flags, and a table holds
one slot for each visit seen.  A new grant on a strip requires every slot on that strip to
be resolved. -/

namespace Demos.ATC.Issued

/-- `opened` and `entered` cover the whole history of the visit.  The other flags record
progress through the two resolution sequences after the latest issue or entry. -/
structure Flags where
  opened : Bool := false
  entered : Bool := false
  clear : Bool := false
  completed : Bool := false
  cancelled : Bool := false
  acknowledged : Bool := false
  stopped : Bool := false
  reported : Bool := false
  deriving DecidableEq, Repr

def next (s : Flags) : Fact → Flags
  | .proposed | .withheld | .withdrawn => s
  | .issued => { opened := true, entered := s.entered }
  | .entered => { opened := true, entered := true }
  | .clear => { s with clear := true }
  | .completionReport => { s with completed := s.completed || s.clear }
  | .cancel => { s with cancelled := true }
  | .acknowledge => { s with acknowledged := s.acknowledged || s.cancelled }
  | .stopShort => { s with stopped := s.stopped || s.acknowledged }
  | .stopReport => { s with reported := s.reported || s.stopped }

def Flags.unresolved (s : Flags) : Bool :=
  s.opened && !(s.completed || (!s.entered && s.reported))

/-- One slot for each visit seen, newest first. -/
abbrev Table (κ : Type) := List (Visit κ × Flags)

variable {κ : Type} [DecidableEq κ]

def Table.get (t : Table κ) (v : Visit κ) : Flags :=
  match t.find? fun p => decide (p.1 = v) with
  | some p => p.2
  | none => {}

def Table.record (t : Table κ) (e : Event κ) : Table κ :=
  if t.any fun p => decide (p.1 = e.visit) then
    t.map fun p => if p.1 = e.visit then (p.1, next p.2 e.fact) else p
  else (e.visit, next {} e.fact) :: t

def run (h : List (Event κ)) : Table κ := h.foldl Table.record []

/-- No slot on the physical strip holds an unresolved visit. -/
def Table.free (t : Table κ) (r : Runway) : Bool :=
  t.all fun p => !(decide (p.1.runway = r) && p.2.unresolved)

end Demos.ATC.Issued
