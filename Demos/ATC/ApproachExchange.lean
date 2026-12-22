module

public import Demos.ATC.ApproachWords

@[expose] public section

/-! In a visit with overlapping instructions, the caller supplies a distinct number for each
instruction and directs each response to the instruction it answers.  A request for a missing
readback belongs to the same exchange.  A reply covering several instructions contributes a
record to each exchange.  The visit history determines physical and clearance findings.
The exchange histories determine acknowledgment, readback, and request duties. -/

namespace Demos.ATC.Approach.Exchange

structure Item where
  number : Nat
  call : Call

def projection (i : Nat) (log : List Item) : List Call :=
  (log.filter (fun x => x.number == i)).map Item.call

def update (k : Key) (table : Nat → UInt64) (x : Item) (i : Nat) : UInt64 :=
  if x.number == i then (answer k (table i) x.call).state else table i

def replay (k : Key) (log : List Item) : Nat → UInt64 :=
  log.foldl (update k) (fun _ => 0)

theorem exact_word (k : Key) (log : List Item) (i : Nat) :
    replay k log i = final k (projection i log) := by
  induction log using Issued.concat_induction with
  | nil => rfl
  | concat xs x ih =>
    have step : replay k (xs ++ [x]) i = update k (replay k xs) x i := by
      simp [replay, List.foldl_append]
    rw [step, update, ih]
    by_cases same : x.number = i
    · have p : projection i (xs ++ [x]) = projection i xs ++ [x.call] := by
        simp [projection, same]
      rw [p, final_concat, ite_eq_left (beq_iff_eq.mpr same)]
    · have p : projection i (xs ++ [x]) = projection i xs := by
        simp [projection, same]
      rw [p, ite_eq_right (by simpa using same)]

theorem represents (k : Key) (log : List Item) (i : Nat) :
    Represents k.visit (history (projection i log)) (unpack (replay k log i)) := by
  rw [exact_word, final_eq, (pack_spec _).1]
  exact run_represents _ _

theorem reply_duties (k : Key) (log : List Item) (i : Nat) :
    let h := history (projection i log)
    let d := (unpack (replay k log i)).duties
    (d.ack = true ↔ AckDue h k.visit) ∧
      (d.readback = true ↔ ReadbackDue h k.visit) ∧
      (d.request = true ↔ RequestDue h k.visit) := by
  have r := represents k log i
  exact ⟨r.ack, r.readback, r.request⟩

theorem unrelated (k : Key) (log later : List Item) (i : Nat)
    (other : ∀ x ∈ later, x.number ≠ i) :
    replay k (log ++ later) i = replay k log i := by
  have none : later.filter (fun x => x.number == i) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa using other)
  rw [exact_word, exact_word]
  simp [projection, none]

end Demos.ATC.Approach.Exchange
