module

public import Demos.ATC.SpecialBounds
public import Demos.ATC.SpecialExport
public import Demos.ATC.FindingsExport

@[expose] public section

namespace Demos.ATC.Special.Bounds

open Wasm LeanExe.Pipeline Demos.ATC.BoundedReadings

variable (env : HostEnv Unit) (movement aggregation : Store Unit)

def Returns (index : Nat) (args : List UInt64) (word : UInt64) : Prop :=
  Runs false env Special.compiled.module index movement (args.map Value.i64).reverse
    fun s vs => s = movement ∧ vs = [.i64 word]

def Series (index : Nat) (args : UInt64 → Bool → List UInt64)
    (lo hi : UInt64) (obs : Option Bool) (P : Rat → Bool → Prop) : Prop :=
  ∃ (answers : UInt64 × Bool → Findings.Outcome) (grade : UInt64),
    (∀ p ∈ pairs lo hi obs,
      Returns env movement index (args p.1 p.2) (Findings.code (answers p))) ∧
    Findings.Checks Findings.compiled.module env aggregation 5
      ((pairs lo hi obs).map answers) grade ∧ Reads lo hi obs P grade

private theorem series {index : Nat} {args : UInt64 → Bool → List UInt64}
    {lo hi : UInt64} {obs : Option Bool} {P : Rat → Bool → Prop}
    (test : UInt64 → Bool → UInt64)
    (call : ∀ d b, Returns env movement index (args d b) (test d b))
    (whole : ∀ d b, (test d b = 1 ↔ P (d.toNat : Rat) b) ∧
      (test d b = 2 ↔ ¬P (d.toNat : Rat) b))
    (read : Reads lo hi obs P (evaluate lo hi obs test)) :
    Series env movement aggregation index args lo hi obs P := by
  have good (d : UInt64) (b : Bool) : test d b = 1 ∨ test d b = 2 := by
    by_cases h : P (d.toNat : Rat) b
    · exact .inl ((whole d b).1.mpr h)
    · exact .inr ((whole d b).2.mpr h)
  rw [evaluate_result lo hi obs test good] at read
  refine ⟨fun p => outcome (test p.1 p.2), _, ?_, Findings.checks env aggregation 5 _, read⟩
  intro p _
  have eq : Findings.code (outcome (test p.1 p.2)) = test p.1 p.2 := by
    rcases good p.1 p.2 with h | h <;> rw [h] <;> rfl
  rw [eq]
  exact call p.1 p.2

theorem pad_calls (lo hi : UInt64) (conflict : Option Bool) (markings instructed : Bool) :
    Series env movement aggregation 7
      (fun d c => [d, bit c, bit markings, bit instructed])
      lo hi conflict (Pads markings instructed) :=
  series env movement aggregation
    (fun d c => simultaneous d (bit c) (bit markings) (bit instructed))
    (fun d c => simultaneous_call env movement d (bit c) (bit markings) (bit instructed))
    (pads_whole markings instructed) (pads lo hi conflict markings instructed)

theorem departure_calls {l f : UInt64} (valid : PairValid l f) (lo hi : UInt64)
    (marks : Option Bool) (airborne beyond turned : Bool) :
    Series env movement aggregation 8
      (fun d b => [l, f, d, bit airborne, bit beyond, bit turned, bit b])
      lo hi marks (DepartureAhead l.toNat f.toNat airborne beyond turned) :=
  series env movement aggregation
    (fun d b => waterDeparture l f d (bit airborne) (bit beyond) (bit turned) (bit b))
    (fun d b =>
      waterDeparture_call env movement l f d (bit airborne) (bit beyond) (bit turned) (bit b))
    (departure_whole valid airborne beyond turned)
    (departure valid lo hi marks airborne beyond turned)

theorem arrival_calls {l f : UInt64} (valid : PairValid l f) (lo hi : UInt64)
    (marks : Option Bool) (landing landed clear day : Bool) :
    Series env movement aggregation 9
      (fun d b => [l, f, d, bit landing, bit landed, bit clear, bit day, bit b])
      lo hi marks (ArrivalAhead l.toNat f.toNat landing landed clear day) :=
  series env movement aggregation
    (fun d b => waterArrival l f d (bit landing) (bit landed) (bit clear) (bit day) (bit b))
    (fun d b =>
      waterArrival_call env movement l f d (bit landing) (bit landed) (bit clear) (bit day) (bit b))
    (arrival_whole valid landing landed clear day)
    (arrival valid lo hi marks landing landed clear day)

end Demos.ATC.Special.Bounds
