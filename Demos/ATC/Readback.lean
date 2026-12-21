module

public import Demos.ATC.Transfer

@[expose] public section

/-! One register per hold instruction.  The key binds the aircraft, hold
limit and visit.  A repeated instruction has a fresh key.  An omission is
recorded once the opportunity to respond has passed.  Withdrawal of a
crossing approval or change of controller is not a readback. -/

namespace Demos.ATC.Readback

inductive Report where
  | issued
  | answer (wordsCorrect identified : Bool)
  | omitted
  | request
  | other
  deriving DecidableEq, Repr

structure Entry where
  key : UInt64
  report : Report
  deriving Repr

/-- Most recent first, projected onto one instruction. -/
def reports (key : UInt64) (log : List Entry) : List Report :=
  log.filterMap fun e => if e.key = key then some e.report else none

def latestAnswer : List Report → Option Bool
  | [] | .issued :: _ => none
  | .answer w i :: _ => some (w && i)
  | .omitted :: _ => some false
  | _ :: tail => latestAnswer tail

def needsRequest : List Report → Bool
  | [] | .issued :: _ | .request :: _ => false
  | .answer w i :: _ => !(w && i)
  | .omitted :: _ => true
  | .other :: tail => needsRequest tail

def Due (h : List Report) : Prop := .issued ∈ h ∧ latestAnswer h ≠ some true

def Ask (h : List Report) : Prop := .issued ∈ h ∧ needsRequest h = true

/-- 0 unissued, 1 awaiting a reply, 2 request or correction required,
3 correct readback.  Codes 1 and 2 still require the pilot's response. -/
def status (h : List Report) : UInt64 :=
  if .issued ∈ h then
    if needsRequest h then 2 else if latestAnswer h = some true then 3 else 1
  else 0

theorem needs_bad (h : List Report) : needsRequest h = true → latestAnswer h = some false := by
  induction h with
  | nil => simp [needsRequest]
  | cons x h ih =>
    cases x <;> simp [needsRequest, latestAnswer] <;> grind

theorem meaning (h : List Report) :
    ((status h = 1 ∨ status h = 2) ↔ Due h) ∧
    (status h = 2 ↔ Ask h) ∧
    (status h = 3 ↔ .issued ∈ h ∧ latestAnswer h = some true) ∧
    (status h = 0 ↔ .issued ∉ h) ∧ status h ≤ 3 := by
  have bad := needs_bad h
  unfold status Due Ask
  repeat' split
  all_goals grind

def tag : Report → UInt64
  | .issued => 0
  | .answer _ _ => 1
  | .omitted => 2
  | .request => 3
  | .other => 4

def facts : Report → UInt64
  | .answer w i => (if w then 1 else 0) + (if i then 2 else 0)
  | _ => 0

/-- The second word is 1 for valid input and 2 for malformed input. -/
def readback (key state visit op bits : UInt64) : UInt64 × UInt64 :=
  if state > 3 || op > 4 || bits > 3 || (op != 1 && bits != 0) then (state, 2)
  else if key != visit then (state, 1)
  else if op = 0 then (1, 1)
  else if state = 0 then (0, 1)
  else if op = 1 && bits == 3 then (3, 1)
  else if op = 1 || op = 2 then (2, 1)
  else if op = 3 && state == 2 then (1, 1)
  else (state, 1)

def update (key state : UInt64) (e : Entry) : UInt64 × UInt64 :=
  readback key state e.key (tag e.report) (facts e.report)

theorem addressed (k : UInt64) (h : List Report) (r : Report) :
    readback k (status h) k (tag r) (facts r) = (status (r :: h), 1) := by
  have bad := needs_bad h
  cases r with
  | answer w i =>
    cases w <;> cases i <;>
      simp [readback, tag, facts, status, latestAnswer, needsRequest] <;> grind
  | _ =>
    simp [readback, tag, facts, status, latestAnswer, needsRequest] <;> grind

theorem other_key (k state : UInt64) (e : Entry) (bound : state ≤ 3) (diff : e.key ≠ k) :
    update k state e = (state, 1) := by
  have ok : ¬state > 3 := UInt64.not_lt.2 bound
  unfold update
  cases e.report with
  | answer w i => cases w <;> cases i <;> simp [readback, ok, tag, facts, Ne.symm diff]
  | _ => simp [readback, ok, tag, facts, Ne.symm diff]

theorem update_status (key : UInt64) (h : List Entry) (e : Entry) :
    update key (status (reports key h)) e = (status (reports key (e :: h)), 1) := by
  by_cases eq : e.key = key
  · simp only [update, reports, List.filterMap_cons, eq, ite_true]
    exact addressed key _ e.report
  rw [other_key _ _ _ (meaning _).2.2.2.2 eq]
  simp [reports, eq]

def execute (k : UInt64) (xs : List Entry) : UInt64 :=
  xs.foldl (fun s e => (update k s e).1) 0

theorem history (k : UInt64) (xs : List Entry) :
    execute k xs = status (reports k xs.reverse) := by
  suffices ∀ h : List Entry,
      xs.foldl (fun s e => (update k s e).1) (status (reports k h)) =
        status (reports k (xs.reverse ++ h)) by
    simpa [execute, reports, status, needsRequest, latestAnswer] using this []
  induction xs with
  | nil => intro h; rfl
  | cons e xs ih =>
    intro h
    rw [List.foldl_cons, update_status]
    simpa using ih (e :: h)

theorem duties (k : UInt64) (xs : List Entry) :
    let h := reports k xs.reverse
    ((execute k xs = 1 ∨ execute k xs = 2) ↔ Due h) ∧
    (execute k xs = 2 ↔ Ask h) ∧
    (execute k xs = 3 ↔ .issued ∈ h ∧ latestAnswer h = some true) := by
  rw [history]
  exact ⟨(meaning _).1, (meaning _).2.1, (meaning _).2.2.1⟩

end Demos.ATC.Readback
