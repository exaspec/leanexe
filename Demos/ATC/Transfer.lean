module

public import Demos.ATC.Model

@[expose] public section

/-! Control of one aircraft and completed radio contacts.  Each position key
denotes the controller responsible for the function at that point in the
scenario.  Combined functions may have the same key.  The host supplies
the facts for the specific pair of positions and the instant under test. -/

namespace Demos.ATC.Transfer

structure Station where
  control : UInt64
  radio : UInt64
  deriving DecidableEq, Repr

structure Request where
  action : UInt64
  source : UInt64
  target : UInt64
  facts : UInt64
  deriving Repr

def has (facts mask : UInt64) : Bool := facts &&& mask != 0

def Request.AtTransfer (q : Request) (s : Station) : Prop :=
  has q.facts 1 ∨
    (has q.facts 2 ∧ s.radio = q.target ∧ has q.facts 4)

def Request.Separated (q : Request) : Prop := has q.facts 8

def Request.Jurisdiction (q : Request) : Prop :=
  has q.facts 16 ∨ has q.facts 32

def Request.Notifications (q : Request) : Prop :=
  (has q.facts 64 → has q.facts 128) ∧
  (has q.facts 256 → has q.facts 512) ∧
  (¬ (has q.facts 1024 ∧ has q.facts 2048) → has q.facts 4096)

/-- Action 0 records a completed contact.  Action 1 tests a proposed
transfer under 2-1-15 and 3-1-4.  Action 2 checks prior radio transfer at
the boundary under 2-1-17(a).  Action 3 tests the issuer's authority. -/
def Allows (s : Station) (q : Request) : Prop :=
  q.facts < 16384 ∧
    (q.action = 0 ∨
     (q.action = 1 ∧ q.source = s.control ∧ q.AtTransfer s ∧ q.Separated ∧
       q.Jurisdiction ∧ q.Notifications) ∨
     (q.action = 2 ∧ (s.radio = q.target ∨ has q.facts 8192)) ∨
     (q.action = 3 ∧ q.source = s.control))

def grade (b : Bool) : UInt64 := if b then 1 else 2

def criteria (radio target facts : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if facts < 16384 then
    (grade (has facts 1 || has facts 2 && radio == target && has facts 4),
     grade (has facts 8), grade (has facts 16 || has facts 32),
     grade (!has facts 64 || has facts 128), grade (!has facts 256 || has facts 512),
     grade (has facts 1024 && has facts 2048 || has facts 4096))
  else (0, 0, 0, 0, 0, 0)

def transferOK (radio target facts : UInt64) : Bool :=
  let (a, b, c, d, e, f) := criteria radio target facts
  a == 1 && b == 1 && c == 1 && d == 1 && e == 1 && f == 1

def handoff (owner radio action source target facts : UInt64) : UInt64 × UInt64 × UInt64 :=
  if facts < 16384 && action < 4 then
    if action = 0 then (owner, target, 1)
    else if action = 1 && source == owner && transferOK radio target facts then (target, radio, 1)
    else if action = 2 && (radio == target || has facts 8192) then (owner, radio, 1)
    else if action = 3 && source == owner then (owner, radio, 1)
    else (owner, radio, 0)
  else (owner, radio, 2)

def reply (s : Station) (q : Request) : UInt64 × UInt64 × UInt64 :=
  handoff s.control s.radio q.action q.source q.target q.facts

theorem grade_iff (b : Bool) : grade b = 1 ↔ b = true := by cases b <;> decide

theorem criteria_iff (s : Station) (q : Request) (valid : q.facts < 16384) :
    let row := criteria s.radio q.target q.facts
    (row.1 = 1 ↔ q.AtTransfer s) ∧ (row.2.1 = 1 ↔ q.Separated) ∧
    (row.2.2.1 = 1 ↔ q.Jurisdiction) ∧
    (row.2.2.2.1 = 1 ↔ (has q.facts 64 → has q.facts 128)) ∧
    (row.2.2.2.2.1 = 1 ↔ (has q.facts 256 → has q.facts 512)) ∧
    (row.2.2.2.2.2 = 1 ↔ (¬ (has q.facts 1024 ∧ has q.facts 2048) → has q.facts 4096)) := by
  simp only [Request.AtTransfer, Request.Separated, Request.Jurisdiction, criteria, valid,
    ite_true, grade_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  simp only [← Bool.not_eq_true]
  grind only

theorem transferOK_iff (s : Station) (q : Request) :
    transferOK s.radio q.target q.facts = true ↔
      q.facts < 16384 ∧ q.AtTransfer s ∧ q.Separated ∧ q.Jurisdiction ∧ q.Notifications := by
  by_cases valid : q.facts < 16384
  · obtain ⟨a, b, c, d, e, f⟩ := criteria_iff s q valid
    simp only [transferOK, Bool.and_eq_true, beq_iff_eq, a, b, c, d, e, f, Request.Notifications]
    grind only
  simp [transferOK, criteria, valid]

theorem reply_iff (s : Station) (q : Request) :
    (reply s q).2.2 = 1 ↔ Allows s q := by
  have fact := transferOK_iff s q
  simp only [reply, handoff, Allows, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  repeat' split
  all_goals grind only

/-- Accepted radio and control changes, newest first. -/
inductive Change where
  | radio (position : UInt64)
  | control (position : UInt64)
  deriving DecidableEq, Repr

def responsible (start : UInt64) : List Change → UInt64
  | [] => start
  | .control p :: _ => p
  | .radio _ :: h => responsible start h

def frequency (start : UInt64) : List Change → UInt64
  | [] => start
  | .radio p :: _ => p
  | .control _ :: h => frequency start h

def atHistory (s : Station) (h : List Change) : Station :=
  ⟨responsible s.control h, frequency s.radio h⟩

open Classical in
noncomputable def record (s : Station) (h : List Change) (q : Request) : List Change :=
  if Allows (atHistory s h) q then
    if q.action = 0 then .radio q.target :: h
    else if q.action = 1 then .control q.target :: h else h
  else h

def step (s : Station) (q : Request) : Station :=
  ⟨(reply s q).1, (reply s q).2.1⟩

theorem step_record (s : Station) (h : List Change) (q : Request) :
    step (atHistory s h) q = atHistory s (record s h q) := by
  unfold record
  rw [← reply_iff]
  simp only [step, reply, handoff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  repeat' (first | rfl | split)
  all_goals grind only [atHistory, responsible, frequency]

theorem history (s : Station) (qs : List Request) (h : List Change) :
    qs.foldl step (atHistory s h) = atHistory s (qs.foldl (record s) h) := by
  induction qs generalizing h with
  | nil => rfl
  | cons q qs ih => rw [List.foldl_cons, List.foldl_cons, step_record, ih]

theorem next_iff (s : Station) (qs : List Request) (q : Request) :
    (reply (qs.foldl step s) q).2.2 = 1 ↔ Allows (atHistory s (qs.foldl (record s) [])) q := by
  rw [← history]
  exact reply_iff _ _

theorem contact_keeps_control (s : Station) (source target facts : UInt64) :
    (step s ⟨0, source, target, facts⟩).control = s.control := by
  simp [step, reply, handoff]
  split <;> rfl

end Demos.ATC.Transfer
