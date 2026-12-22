module

public import Demos.ATC.MarkingReceipt
public import Demos.ATC.MarkingExport

@[expose] public section

/-! The marking calls of the host at issue and at the entry, on the compiled module of the
marking test.  At issue tick `t` the host folds `observe` from zero state words over the received
reports with the query words of the binding and the entry interval `t` to `t`, and calls
`conclude` with `t`, `t`, and completeness word 1.  It does the same for the received passage
reports, and reads the two status words with `reading`: favorable when the first is not 4
(inconsistent) and the second is 1 (met).  For the physical test it folds `observe` over every
report of a stream prefix with the entry interval, and calls `conclude` with the entry interval
and the supplied completeness word.  The identity words of the calls are arbitrary.  The
assumptions of `Demos.ATC.Marking.Series` and `Demos.ATC.MarkingReceipt` apply, except that the
calls at issue pass completeness word 1 for any received record: the word excludes a missing
observation, and the reading reads only the status words 4 and 1, which do not depend on it. -/

namespace Demos.ATC.Marking.Receipt

open Wasm LeanExe.Pipeline

/-- The host's reading of the status words of its two `conclude` calls at issue. -/
def reading (consistency passage : UInt64) : Bool := consistency != 4 && passage == 1

theorem reading_code (s₁ s₂ : Status) :
    reading (statusCode s₁) (statusCode s₂) = (s₁ != .inconsistent && s₂ == .met) := by
  cases s₁ <;> cases s₂ <;> rfl

/-- For every received record and issue tick, the host's two call series return code 0 at every
call, and the reading of their status words is the reading `evidence` and holds exactly when the
record is `Evident`. -/
theorem calls (env : HostEnv Unit) (store : Store Unit) (b : Binding) (t : UInt64)
    (l : List Report) :
    ∃ all only : StateWords, ∃ c₁ c₂ : UInt64,
      Observes compiled.module env store (b.query ⟨t, t⟩) ⟨0, 0, 0⟩ l all ∧
      Observes compiled.module env store (b.query ⟨t, t⟩) ⟨0, 0, 0⟩ (passages l) only ∧
      (∀ i, Returned compiled.module env store 16 ([i] ++ all.list ++ [t, t, 1]) [i, 0, c₁]) ∧
      (∀ i, Returned compiled.module env store 16 ([i] ++ only.list ++ [t, t, 1]) [i, 0, c₂]) ∧
      reading c₁ c₂ = evidence b t l ∧
      (reading c₁ c₂ = true ↔ Evident (b.query ⟨t, t⟩) l) := by
  obtain ⟨all, oa, s₁, a₁, -, r₁⟩ := series env store (b.query ⟨t, t⟩) l true
  obtain ⟨only, oo, s₂, a₂, -, r₂⟩ := series env store (b.query ⟨t, t⟩) (passages l) true
  have e₁ : classify (b.query ⟨t, t⟩) l true = s₁ := (classify_iff _ _ _ _).mpr a₁
  have e₂ : classify (b.query ⟨t, t⟩) (passages l) true = s₂ := (classify_iff _ _ _ _).mpr a₂
  have rd : reading (statusCode s₁) (statusCode s₂) = evidence b t l := by
    rw [reading_code, evidence, e₁, e₂]
  refine ⟨all, only, statusCode s₁, statusCode s₂, oa, oo, r₁, r₂, rd, ?_⟩
  rw [rd]
  exact evidence_iff b t l

/-- On every stream with an issue marker, the calls on the reports received before it give the
reading at issue. -/
theorem stream_calls (env : HostEnv Unit) (store : Store Unit) (b : Binding) {s : List Item}
    {t : UInt64} {l : List Report} (iss : atIssue s = some (t, l)) :
    ∃ all only : StateWords, ∃ c₁ c₂ : UInt64,
      Observes compiled.module env store (b.query ⟨t, t⟩) ⟨0, 0, 0⟩ l all ∧
      Observes compiled.module env store (b.query ⟨t, t⟩) ⟨0, 0, 0⟩ (passages l) only ∧
      (∀ i, Returned compiled.module env store 16 ([i] ++ all.list ++ [t, t, 1]) [i, 0, c₁]) ∧
      (∀ i, Returned compiled.module env store 16 ([i] ++ only.list ++ [t, t, 1]) [i, 0, c₂]) ∧
      issueFinding b s = some (reading c₁ c₂) ∧
      (reading c₁ c₂ = true ↔ Evident (b.query ⟨t, t⟩) l) := by
  obtain ⟨all, only, c₁, c₂, oa, oo, r₁, r₂, rd, ev⟩ := calls env store b t l
  refine ⟨all, only, c₁, c₂, oa, oo, r₁, r₂, ?_, ev⟩
  simp [issueFinding, iss, rd]

/-- On every stream prefix with an entry marker, the calls on all its reports with the entry
interval and the supplied completeness word return the physical answer, which is the
specification's. -/
theorem physical_calls (env : HostEnv Unit) (store : Store Unit) (b : Binding) (complete : Bool)
    {s : List Item} {e : Interval} (en : entryOf s = some e) :
    ∃ out : StateWords, Observes compiled.module env store (b.query e) ⟨0, 0, 0⟩ (reports s) out ∧
      ∃ st, physical b complete s = some st ∧ Answers (b.query e) (reports s) complete st ∧
        ∀ i, Returned compiled.module env store 16
          ([i] ++ out.list ++ [e.lo, e.hi, bit complete]) [i, 0, statusCode st] := by
  obtain ⟨out, o, st, a, -, r⟩ := series env store (b.query e) (reports s) complete
  refine ⟨out, o, st, ?_, a, r⟩
  simp [physical, en, (classify_iff _ _ _ _).mpr a]

#print axioms calls
#print axioms stream_calls
#print axioms physical_calls

end Demos.ATC.Marking.Receipt
