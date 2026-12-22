module

public import Demos.ATC.ReopeningInput
public import Demos.ATC.ReopeningExport
public import Demos.ATC.FacilityPlanExport

@[expose] public section

/-! The host chooses an identifier for each alternative.  The compiled FacilityPlan functions
echo it, and the host checks the echo before combining the other words.  The identifiers may
repeat because this proof pairs each reply with its call.  The facility and reopening modules
may have different stores. -/

namespace Demos.ATC.Reopening.Input

open Wasm LeanExe.Pipeline

structure Tickets where
  report : ReportChoice → UInt64
  selection : SelectionChoice → UInt64
  factor : Fin 7 → Assessment → UInt64

/-- The codes that a host obtained, one function per call. -/
structure Answers where
  authority : ReportChoice → UInt64
  matching : ReportChoice → UInt64
  selection : SelectionChoice → FacilityPlan.Reply4
  factor : Fin 7 → Assessment → UInt64

/-- Each code is a result of the compiled FacilityPlan module's call on the alternative, with
its returned identifier, for the opening of airport 1 and runway 1 at `version`. -/
def Obtained (env : HostEnv Unit) (store : Store Unit) (o : Observation) (version : UInt64)
    (ids : Tickets) (k : Answers) : Prop :=
  (∀ x ∈ reportChoices o, FacilityPlan.Returned FacilityPlan.compiled.module env store 10
    [ids.report x, x.issuer.word] [ids.report x, k.authority x]) ∧
  (∀ x ∈ reportChoices o, FacilityPlan.Returned FacilityPlan.compiled.module env store 13
    [ids.report x, 1, 1, version, 1, x.airport.word, x.runway.word, o.reported, x.action.word]
    [ids.report x, k.matching x]) ∧
  (∀ s ∈ selectionChoices o, FacilityPlan.Returned FacilityPlan.compiled.module env store 8
    [ids.selection s, s.selector.word, boolWord s.delegation, boolWord s.affected,
      boolWord s.coordinated, boolWord s.competing, boolWord s.windFirst, boolWord s.compliant]
    (k.selection s).list) ∧
  ∀ i, ∀ a ∈ categoryChoices o i, FacilityPlan.Returned FacilityPlan.compiled.module env store 9
    [ids.factor i a, UInt64.ofNat (i.val + 1), a.knownWord, a.consideredWord]
    [ids.factor i a, k.factor i a]

/-- The words that the host fuses from the codes it obtained. -/
def answerFindings (o : Observation) (k : Answers) : Findings UInt64 where
  authority := fuse ((reportChoices o).map k.authority)
  matching := fuse ((reportChoices o).map k.matching)
  selector := fuse ((selectionChoices o).map fun s => (k.selection s).a)
  coordination := fuse ((selectionChoices o).map fun s => (k.selection s).b)
  wind := fuse ((selectionChoices o).map fun s => (k.selection s).c)
  procedures := fuse ((selectionChoices o).map fun s => (k.selection s).d)
  factors :=
    if (List.finRange 7).all fun i => fuse ((categoryChoices o i).map (k.factor i)) == 1 then 1
    else if (List.finRange 7).any fun i => fuse ((categoryChoices o i).map (k.factor i)) == 2
    then 2
    else 4

/-- The compiled module returns the codes of the word functions. -/
theorem obtained_words (env : HostEnv Unit) (store : Store Unit) (o : Observation)
    (version : UInt64) (ids : Tickets) :
    Obtained env store o version ids
      ⟨authorityCode, matchingCode version o.reported,
        fun s => { selectionReply s with id := ids.selection s }, categoryCode⟩ :=
  ⟨fun x _ => FacilityPlan.call_authority env store (ids.report x) x.issuer.word,
    fun x _ => FacilityPlan.call_report env store (ids.report x) 1 1 version 1 x.airport.word
      x.runway.word o.reported x.action.word,
    fun s _ => FacilityPlan.call_selection env store (ids.selection s)
      s.selector.word (boolWord s.delegation)
      (boolWord s.affected) (boolWord s.coordinated) (boolWord s.competing) (boolWord s.windFirst)
      (boolWord s.compliant),
    fun i a _ => FacilityPlan.call_factor env store (ids.factor i a) (UInt64.ofNat (i.val + 1))
      a.knownWord a.consideredWord⟩

theorem second {a b c d : UInt64} (e : [a, b] = [c, d]) : b = d := by
  simp only [List.cons.injEq, and_true] at e
  exact e.2

theorem reply4_of_list {r r' : FacilityPlan.Reply4} (e : r.list = r'.list) : r = r' := by
  cases r
  cases r'
  simp only [FacilityPlan.Reply4.list, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- The codes that the host obtained from the compiled module give the computed words. -/
theorem obtained_findings {env : HostEnv Unit} {store : Store Unit} {o : Observation}
    {version : UInt64} {ids : Tickets} {k : Answers} (h : Obtained env store o version ids k) :
    answerFindings o k = inputFindings o version := by
  obtain ⟨ha, hm, hs, hf⟩ := h
  have auth : ∀ x ∈ reportChoices o, k.authority x = authorityCode x := fun x m =>
    second (returned_unique (ha x m)
      (FacilityPlan.call_authority env store (ids.report x) x.issuer.word))
  have mat : ∀ x ∈ reportChoices o, k.matching x = matchingCode version o.reported x :=
    fun x m => second (returned_unique (hm x m)
      (FacilityPlan.call_report env store (ids.report x) 1 1 version 1 x.airport.word
        x.runway.word o.reported x.action.word))
  have sel : ∀ s ∈ selectionChoices o,
      k.selection s = { selectionReply s with id := ids.selection s } := fun s m =>
    reply4_of_list (returned_unique (hs s m)
      (FacilityPlan.call_selection env store (ids.selection s)
      s.selector.word (boolWord s.delegation) (boolWord s.affected) (boolWord s.coordinated)
      (boolWord s.competing) (boolWord s.windFirst) (boolWord s.compliant)))
  have fac : ∀ i, ∀ a ∈ categoryChoices o i, k.factor i a = categoryCode i a := fun i a m =>
    second (returned_unique (hf i a m) (FacilityPlan.call_factor env store (ids.factor i a)
      (UInt64.ofNat (i.val + 1)) a.knownWord a.consideredWord))
  have cat (i : Fin 7) : fuse ((categoryChoices o i).map (k.factor i)) = categoryWord o i := by
    rw [categoryWord, List.map_congr_left (fac i)]
  simp only [answerFindings, inputFindings, safetyWord, cat, List.map_congr_left auth,
    List.map_congr_left mat,
    List.map_congr_left fun s m => congrArg FacilityPlan.Reply4.a (sel s m),
    List.map_congr_left fun s m => congrArg FacilityPlan.Reply4.b (sel s m),
    List.map_congr_left fun s m => congrArg FacilityPlan.Reply4.c (sel s m),
    List.map_congr_left fun s m => congrArg FacilityPlan.Reply4.d (sel s m)]

/-- For codes that the host obtained from the compiled FacilityPlan module in the environment `env'`
and store `store'`, the compiled Reopening module's call in `env` and `store` on the fused words
returns one reply, whose code is 1 exactly when the runway is recorded closed, the proposed version
is newer, and every complete record that fits the observation has every positive result. -/
theorem input_calls (env env' : HostEnv Unit) (store store' : Store Unit) (c v version : UInt64)
    (o : Observation) (ids : Tickets) (k : Answers) (h : Obtained env' store' o version ids k) :
    ∃ code closed next, Returned compiled.module env store 6
        [c, v, 4, version, (answerFindings o k).authority, (answerFindings o k).matching,
          (answerFindings o k).selector, (answerFindings o k).coordination,
          (answerFindings o k).wind, (answerFindings o k).procedures,
          (answerFindings o k).factors] [code, closed, next] ∧
      (∀ res, Returned compiled.module env store 6
        [c, v, 4, version, (answerFindings o k).authority, (answerFindings o k).matching,
          (answerFindings o k).selector, (answerFindings o k).coordination,
          (answerFindings o k).wind, (answerFindings o k).procedures,
          (answerFindings o k).factors] res → res = [code, closed, next]) ∧
      (code = 1 ↔ c = 1 ∧ v < version ∧ ∀ r, Fits o r → Positive 1 1 version r.evidence) := by
  rw [obtained_findings h]
  refine ⟨_, _, _, call_step env store _ _ _ _ _ _ _ _ _ _ _, fun res r =>
    returned_unique r (call_step env store _ _ _ _ _ _ _ _ _ _ _), input_code c v version o⟩

#print axioms obtained_words
#print axioms obtained_findings
#print axioms input_calls

end Demos.ATC.Reopening.Input
