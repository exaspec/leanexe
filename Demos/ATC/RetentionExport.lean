module

public import Demos.ATC.RetentionVerified
public import Demos.ATC.RetentionProof
public import Verified.Call

@[expose] public section

/-! The export `retention` of `atcRetention.wasm`, function 17: ten argument words in the order of
`Demos/ATC/Retention.lean` and two result words, the findings word and the disposition word.  The
call keeps the store and holds no state between calls.

The theorems carry no premise on the host.  The host's obligations and the model's assumptions
are those that the module documentation of `Demos/ATC/RetentionSpec.lean` lists, among them one
row for each class of a record, no input for exceptions, and an incomplete inventory for any fact
that selects the rules (the parties, the date, or required mitigations) and that the host cannot
establish.  The host passes the words of the canonical row that describes its evidence,
`Row.words`, and reads the findings and the disposition as `Row.findings` and `Row.disposition`
describe them.  Words that are not the words of a canonical row return 0 and 0. -/

namespace Demos.ATC.Retention

open Wasm LeanExe.Pipeline

/-- The ten argument words in host order. -/
def arguments (k f h c p pc s sc q v : UInt64) : List Value :=
  [k, f, h, c, p, pc, s, sc, q, v].map Value.i64

/-- The two result words in host order: findings and disposition. -/
def results (out : UInt64 × UInt64) : List Value := [out.1, out.2].map Value.i64

/-- Every run of function 17 on the arguments returns `out` and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (k f h c p pc s sc q v : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 17 store (arguments k f h c p pc s sc q v).reverse fun final vs =>
    final = store ∧ vs = (results out).reverse

theorem call (env : HostEnv Unit) (store : Store Unit) (k f h c p pc s sc q v : UInt64) :
    Returned compiled.module env store k f h c p pc s sc q v
      (retention k f h c p pc s sc q v) := by
  have e := compiled.retention.pure env store (k, f, h, c, p, pc, s, sc, q, v)
  refine e.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every ten words.  Words that are the words of no canonical row return findings 0 and
disposition 0.  The words of a canonical row return the specification's findings word and
disposition word for that row, and that disposition is not 0. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k f h c p pc s sc q v : UInt64),
    ∃ out, Returned mod env store k f h c p pc s sc q v out ∧
      ((¬ ∃ r : Row, r.Canonical ∧ r.words = [k, f, h, c, p, pc, s, sc, q, v]) →
        out = (0, 0)) ∧
      ∀ r : Row, r.Canonical → r.words = [k, f, h, c, p, pc, s, sc, q, v] →
        out = (r.findings, r.disposition) ∧ out.2 ≠ 0

theorem behavior : Behavior compiled.module := by
  intro env store k f h c p pc s sc q v
  obtain ⟨wf, bad, good⟩ := retention_words k f h c p pc s sc q v
  refine ⟨_, call env store k f h c p pc s sc q v, fun none => bad ?_, fun r hr e => ?_⟩
  · cases w : wellFormed k f h c p pc s sc q v
    · rfl
    · exact absurd (wf.mp w) none
  · rw [good r hr e]
    exact ⟨rfl, disposition_ne_zero r⟩

/-- Every canonical row through the module's call, in the specification's terms: the findings
word holds `finding r rule` for each rule, and the disposition word holds `Retain`,
`Undetermined`, `Contradictory`, `Incomplete`, and `TermsEnded`. -/
def Rows (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (r : Row), r.Canonical →
    Returned mod env store r.kind.code r.facts.bits r.held.code r.content.code
      r.primary.status r.primary.count r.secondary.status r.secondary.count r.request.code
      r.inventory.code (r.findings, r.disposition)

theorem rows : Rows compiled.module := by
  intro env store r hr
  have e := call env store r.kind.code r.facts.bits r.held.code r.content.code
    r.primary.status r.primary.count r.secondary.status r.secondary.count r.request.code
    r.inventory.code
  rw [show retention r.kind.code r.facts.bits r.held.code r.content.code r.primary.status
      r.primary.count r.secondary.status r.secondary.count r.request.code r.inventory.code =
      r.call from rfl, call_eq r hr] at e
  exact e

/-- Class 6 training after June 9, 2004 with continuing access, whose class clock has ended. -/
def continuing : Row :=
  ⟨.access, ⟨false, false, false, true, false⟩, .yes, .yes, .elapsed 30, .running, .absent,
    .complete⟩

/-- An accident or incident with a pedestrian alone after June 9, 2004, at 12 complete months. -/
def pedestrianEnded : Row :=
  ⟨.incident, ⟨false, false, true, true, false⟩, .yes, .yes, .unknown, .elapsed 12, .absent,
    .complete⟩

/-- Nonvacuous runs: through the module's call, the continuing access retains the record with the
class 6 term elapsed, 139.329(f)(1) pending, and its content met, and the pedestrian record has
its 139.329(f)(2) term elapsed and its content met, with the minimum terms ended. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 6 8 1 1 2 30 1 0 0 1 (139, 1) ∧
      continuing.Canonical ∧ continuing.words = [6, 8, 1, 1, 2, 30, 1, 0, 0, 1] ∧
      (continuing.findings, continuing.disposition) = (139, 1) ∧
      finding continuing .general = .elapsed ∧ finding continuing .trainingTerm = .pending ∧
      finding continuing .trainingContent = .met ∧ Retain continuing ∧
      Returned compiled.module env store 7 12 1 1 0 0 2 12 0 1 (12800, 16) ∧
      pedestrianEnded.Canonical ∧ pedestrianEnded.words = [7, 12, 1, 1, 0, 0, 2, 12, 0, 1] ∧
      (pedestrianEnded.findings, pedestrianEnded.disposition) = (12800, 16) ∧
      finding pedestrianEnded .general = .notApplicable ∧
      finding pedestrianEnded .incidentTerm = .elapsed ∧
      finding pedestrianEnded .incidentContent = .met ∧ TermsEnded pedestrianEnded := by
  have c1 : continuing.Canonical := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have c2 : pedestrianEnded.Canonical := ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have r1 := rows env store continuing c1
  have r2 := rows env store pedestrianEnded c2
  have v1 : (continuing.findings, continuing.disposition) = ((139 : UInt64), (1 : UInt64)) := by
    decide +kernel
  have v2 : (pedestrianEnded.findings, pedestrianEnded.disposition) =
      ((12800 : UInt64), (16 : UInt64)) := by
    decide +kernel
  rw [v1] at r1
  rw [v2] at r2
  refine ⟨r1, c1, by decide +kernel, v1, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, r2, c2, by decide +kernel, v2, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "retention", 17),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "retention" = some 17 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 10 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store k f h c p pc s sc q v,
      Returned mod env store k f h c p pc s sc q v (retention k f h c p pc s sc q v)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call
#print axioms behavior
#print axioms rows
#print axioms nonvacuous_runs
#print axioms interface

end Demos.ATC.Retention
