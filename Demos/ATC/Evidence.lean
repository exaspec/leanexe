module

public import Demos.ATC.Passage
public import Demos.ATC.Safety

@[expose] public section

/-! An optional simulation adapter. Only a checked sample can supply the
passage event. Other facts and actions still use the ordinary ATC checker. -/

namespace Demos.ATC

inductive Reading where
  | sample (data : Sample)
  | input (i : Input)
  deriving Repr

/-- Inconclusive bounds provide no new fact. Invalid data or a direct attempt
to assert passage causes a gap. -/
def adapt : Reading → Option Input
  | .sample s =>
    if s.Valid then (passage s).map Input.observe else some (.observe .gap)
  | .input (.observe (.passed _ _)) => some (.observe .gap)
  | .input i => some i

theorem observed_origin {a : Airport} {p : Plan} {o : Observation} {h : History}
    (inputs : List Input) (mem : Event.observed o ∈ inputs.foldl (record a p) h) :
    Event.observed o ∈ h ∨ Input.observe o ∈ inputs := by
  induction inputs generalizing h with
  | nil => exact .inl mem
  | cons i inputs ih =>
    rcases ih mem with here | later
    · cases i with
      | observe f =>
        change Event.observed o ∈ Event.observed f :: h at here
        simp at here
        simp only [List.mem_cons, Input.observe.injEq]
        exact here.elim (fun e => .inr (.inl e)) .inl
      | propose c =>
        left
        simp only [record] at here
        split at here <;> simpa using here
    · exact .inr (.tail _ later)

/-- In this adapter, every accepted crossing has a preceding sample for the
designated operation at the designated point. Apply to any prefix ending
immediately before issue. The envelope must contain the physical track. -/
theorem crossing_evidence {a : Airport} {p : Plan} {c : Crossing} {cond : Bool}
    (rs : List Reading)
    (yes : check a p (run a p (rs.filterMap adapt)) (.cross c cond) = .accept) :
    ∃ s, Reading.sample s ∈ rs ∧ s.departure = p.behind ∧ s.point = p.crossing.point ∧
      s.Valid ∧ ∀ x, Admitted s x → x.Beyond := by
  rw [(run_sound a p _).2] at yes
  have past := ((check_iff (replay_represents _ _) _ _).mp yes).2.2.2.1
  obtain bad | present := observed_origin (a := a) (p := p) (h := []) (rs.filterMap adapt) past
  · contradiction
  obtain ⟨r, mem, ev⟩ := List.mem_filterMap.mp present
  cases r with
  | sample s =>
    simp only [adapt] at ev
    split at ev
    · cases eq : passage s with
      | none => simp [eq] at ev
      | some o =>
        have h := (passage_iff s o).mp eq
        simp [eq, h.2.1] at ev
        exact ⟨s, mem, ev.1, ev.2, h.1, h.2.2⟩
    · simp at ev
  | input i =>
    cases i with
    | propose => simp [adapt] at ev
    | observe fact => cases fact <;> simp [adapt] at ev

end Demos.ATC
