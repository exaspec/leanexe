module

public import Demos.ATC.ShiftProof
public import Demos.ATC.JournalExport

@[expose] public section

/-! The host retains the configuration and events independently.  Its two
encoders are injective on the supported values.  Both runs use the same program
and the same interpretation of the configuration. -/

namespace Demos.ATC.Shift

open Ledger Ledger.Words Wasm LeanExe.Pipeline

variable {α κ : Type}

structure Codec (κ α : Type) where
  config : κ → List UInt8
  event : Event α → List UInt8
  config_inj : Function.Injective config
  event_inj : Function.Injective event

def Codec.pack (enc : Codec κ α) (c : κ) (es : List (Event α)) : Journal.Record :=
  ⟨enc.config c, es.map enc.event⟩

abbrev Trace (α : Type) := List (State α × UInt64)

def resume (p : Policy α) : State α → List (Event α) → Trace α
  | _, [] => []
  | s, x :: xs =>
    let r := step p s x
    r :: resume p r.1 xs

def trace (p : Policy α) (es : List (Event α)) := resume p Composite.HostState.start es

theorem resume_append (p : Policy α) (s : State α) (xs ys : List (Event α)) :
    resume p s (xs ++ ys) = resume p s xs ++
      resume p (xs.foldl (fun a e => (step p a e).1) s) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [resume, ih]

theorem trace_append (p : Policy α) (xs ys : List (Event α)) :
    trace p (xs ++ ys) = trace p xs ++ resume p (run p xs) ys :=
  resume_append p _ xs ys

theorem trace_step (p : Policy α) (xs : List (Event α)) (e : Event α) :
    trace p (xs ++ [e]) = trace p xs ++ [(run p (xs ++ [e]), (step p (run p xs) e).2)] := by
  rw [trace_append, run_snoc]
  rfl

def recover (enc : Codec κ α) (policy : κ → Policy α) (reference candidate : κ)
    (es saved : List (Event α)) (n : Nat) : Option (Trace α) :=
  if Journal.compareRecords (enc.pack reference (es.take n)) (enc.pack candidate saved) = 3 then
    some (trace (policy candidate) saved ++ resume (policy candidate)
      (run (policy candidate) saved) (es.drop n))
  else none

/-- Comparison, replay of the submitted prefix, and resumption.  The result
includes every reply, ledger table, and local evidence history at every step. -/
theorem recover_exact [DecidableEq κ] [DecidableEq (Event α)] (enc : Codec κ α) (policy : κ → Policy α) (reference candidate : κ)
    (es saved : List (Event α)) (n : Nat) :
    recover enc policy reference candidate es saved n =
      if reference = candidate ∧ es.take n = saved then some (trace (policy reference) es)
      else none := by
  classical
  unfold recover
  simp only [Codec.pack, Journal.compare_encoded enc.config_inj enc.event_inj]
  split
  · rename_i ok
    obtain ⟨rfl, rfl⟩ := ok
    rw [← trace_append, List.take_append_drop]
  · rfl

/-- The two compiled call sequences, and the only continuation that the
comparison admits.  Every state returned by a successful recovery is the one
the original shift produced. -/
theorem restart (env : HostEnv Unit) (store : Store Unit) (enc : Codec κ α)
    (policy : κ → Policy α) (c d : κ) (es saved : List (Event α)) (n : Nat) :
    let ref := enc.pack c (es.take n)
    let sub := enc.pack d saved
    let pairs := Journal.streams ref sub
    let code := Journal.compareRecords ref sub
    Journal.Calls Journal.compiled.module env store 0 pairs (Journal.run pairs)
      (Journal.outputs pairs) ∧
    Journal.VerdictReturned Journal.compiled.module env store (Journal.run pairs) code ∧
    (code = 3 ↔ c = d ∧ es.take n = saved) ∧
    (recover enc policy c d es saved n = none ↔ ¬ (c = d ∧ es.take n = saved)) ∧
    ∀ t, recover enc policy c d es saved n = some t →
      t = trace (policy c) es ∧
      ∀ k, Steps compiled.module env store (policy c).bind Storage.empty []
        ((run (policy c) (es.take k)).history (policy c).bind) := by
  classical
  intro ref sub pairs code
  obtain ⟨seq, fin, -⟩ := Journal.compare_calls env store ref sub
  refine ⟨seq, fin, Journal.compare_encoded enc.config_inj enc.event_inj _ _ _ _, ?_, ?_⟩
  · rw [recover_exact]
    split <;> simp_all
  · intro t h
    rw [recover_exact] at h
    split at h
    · exact ⟨(Option.some.inj h).symm, fun k => (calls env store (policy c) (es.take k)).1⟩
    · contradiction

end Demos.ATC.Shift
