module

public import Demos.ATC.InspectionVerified
public import Verified.Call

@[expose] public section

/-! The calls of `atcInspection.wasm`.  `updateCall`, `assessCall`, and `combineCall` state each
export's run on every argument vector.  `Interface` states the module's exports, types, and
initial store and the runs of its calls, `Behavior` the results on arbitrary words, and `Series`
the agreement of the host's calls over any history with the specification after every event.

The module keeps no state between calls.  The host keeps the evidence words of each key of its
inventory.  Every key starts from `blankWords` of its key words, whose other words are all 0, and
receives every event of the history from the first, also a key that the host adds to its
inventory later.  For each event, in the order in which the events happened, the host calls
`update` with the evidence words of each key and the event's words (see the record layouts of
`Demos/ATC/InspectionWords.lean`) and keeps the returned evidence words.  The call matches the
event's key against the evidence's key, and the key of a raise also against the report key of a
dissemination or a notification; every other event returns the evidence words unchanged
(`update_other`, and `runWords_only` for a whole history).  The host may therefore call `update`
only for the evidence of the event's key and, for a raise of a condition with second identifier
0, for the evidence of every dissemination key with the condition's identifier and, if the
condition involves contamination or a drift, of every notification key with that identifier.

To grade the finding `f` of the key `k`, the host calls `assess` with the airport's words, the
finding's word, the evidence words of `k`, and the evidence words of the report key, both after the
same events: for every finding of a dissemination or notification key, the evidence of the condition
that the key names; for every finding of another key, any well-formed evidence words, such as those
of `k` (`assess_report_free`).  A finding that does not apply to the key's kind, by the table of
`Demos/ATC/InspectionWords.lean`, is not part of the requirement, and its reply has code 6; for a
finding that applies to the kind, code 6 shows that the key's second identifier or the report key
departs from the trusted inputs.  The host combines the grades of the keys of a requirement, each
with its report key, with `combine`, starting from the grade word 0 (met); `inventory_words` states
that this fold gives the word of `Grade.worst` of the specification's grades, the premise of
`inventory_met`, and since `Grade.worse` is commutative and associative (`Grade.worse_comm`,
`Grade.worse_assoc`), the order of the fold does not matter.  On the words of this procedure every
call returns code 0, except `assess` with code 6 (`Series`); any other nonzero code shows that the
host's words departed from it, and from then on no theorem relates them to the specification.  The
trusted inputs of `Demos/ATC/InspectionSpec.lean` apply unchanged: the order and completeness of the
events, the keys and the inventory, the raises, discharges, lapses, and judgments, and the airport's
facts. -/

namespace Demos.ATC.Inspection

open Wasm LeanExe.Pipeline

/-- Every run of function 68, `update`, returns `out`, the evidence words and the code, and keeps
the store. -/
def Updated (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (e : EvidenceWords)
    (x : ActWords) (out : EvidenceWords × UInt64) : Prop :=
  Runs false env mod 68 store ((e.list ++ x.list).map Value.i64).reverse fun final vs =>
    final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 69, `assess`, returns `out`, the grade word and the code. -/
def Assessed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : AirportWords)
    (f : UInt64) (e r : EvidenceWords) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 69 store ((a.list ++ [f] ++ e.list ++ r.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 70, `combine`, returns `out`, the grade word and the code. -/
def Combined (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (g h : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 70 store [.i64 h, .i64 g] fun final vs =>
    final = store ∧ vs = [.i64 out.2, .i64 out.1]

theorem updateCall (env : HostEnv Unit) (store : Store Unit) (e : EvidenceWords) (x : ActWords) :
    Updated compiled.module env store e x (update e x) := by
  have h := compiled.update.pure env store (e, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem assessCall (env : HostEnv Unit) (store : Store Unit) (a : AirportWords) (f : UInt64)
    (e r : EvidenceWords) : Assessed compiled.module env store a f e r (assess a f e r) := by
  have h := compiled.assess.pure env store (a, f, e, r)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem combineCall (env : HostEnv Unit) (store : Store Unit) (g h : UInt64) :
    Combined compiled.module env store g h (combine g h) := by
  have c := compiled.combine.pure env store (g, h)
  refine c.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "update", 68), (0, "assess", 69),
    (0, "combine", 70), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "update" = some 68 ∧ mod.findExport "assess" = some 69 ∧
    mod.findExport "combine" = some 70 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[68]? =
      some ⟨List.replicate 35 .i64, List.replicate 30 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[69]? =
      some ⟨List.replicate 62 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[70]? =
      some ⟨List.replicate 2 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store e x, Updated mod env store e x (update e x)) ∧
    (∀ env store a f e r, Assessed mod env store a f e r (assess a f e r)) ∧
    ∀ env store g h, Combined mod env store g h (combine g h)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, updateCall, assessCall, combineCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Arbitrary words -/

def IsAirport (w : AirportWords) : Prop := ∃ a, encodeAirport a = w

def IsEvidence (w : EvidenceWords) : Prop := ∃ e, encodeEvidence e = w

/-- The words encode an event: the tag, kind, point, and value words are in range, and a raise,
discharge, or lapse has point and value words 0. -/
def IsEvent (w : ActWords) : Prop := ∃ f : Event, encodeAct f.act = w

def IsFinding (w : UInt64) : Prop := ∃ f, findingWord f = w

def IsGrade (w : UInt64) : Prop := ∃ g, gradeWord g = w

/-- The reply of `update` to any words: code 2 for words that encode no evidence and 3 for words
that encode no event, with the evidence words as received, and otherwise code 0 with the words
of the source evidence after the event. -/
structure UpdateRaw (e : EvidenceWords) (x : ActWords) (out : EvidenceWords × UInt64) :
    Prop where
  evidence : out.2 = 2 ↔ ¬ IsEvidence e
  event : out.2 = 3 ↔ IsEvidence e ∧ ¬ IsEvent x
  valid : out.2 = 0 ↔ IsEvidence e ∧ IsEvent x
  malformed : out.2 ≠ 0 → out.1 = e
  source : ∀ e' (f : Event), encodeEvidence e' = e → encodeAct f.act = x →
    out = (encodeEvidence (advance e' f.act), 0)

/-- The reply of `assess` to any words: code 1, 4, 2, or 5 for the first input that encodes no
airport, finding, evidence, or report evidence, code 6 for a finding that does not fit, each with
the grade word 3 (unknown), and otherwise code 0 with the word of the source grade. -/
structure AssessRaw (a : AirportWords) (f : UInt64) (e r : EvidenceWords)
    (out : UInt64 × UInt64) : Prop where
  airport : out.2 = 1 ↔ ¬ IsAirport a
  finding : out.2 = 4 ↔ IsAirport a ∧ ¬ IsFinding f
  evidence : out.2 = 2 ↔ IsAirport a ∧ IsFinding f ∧ ¬ IsEvidence e
  report : out.2 = 5 ↔ IsAirport a ∧ IsFinding f ∧ IsEvidence e ∧ ¬ IsEvidence r
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ a' f' e' r', encodeAirport a' = a → findingWord f' = f → encodeEvidence e' = e →
    encodeEvidence r' = r →
      out = if fits f' e' r' then (gradeWord (grade a' f' e' r'), 0) else (3, 6)

/-- The reply of `combine` to any words: code 7 with the grade word 3 unless both words are
grade words, and otherwise code 0 with the word of the worse grade. -/
structure CombineRaw (g h : UInt64) (out : UInt64 × UInt64) : Prop where
  grade : out.2 = 7 ↔ ¬ (IsGrade g ∧ IsGrade h)
  valid : out.2 = 0 ↔ IsGrade g ∧ IsGrade h
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ g' h', gradeWord g' = g → gradeWord h' = h → out = (gradeWord (g'.worse h'), 0)

theorem isAirport_iff {w : AirportWords} : IsAirport w ↔ airportOk w = true := airportOk_iff.symm
theorem isEvidence_iff {w : EvidenceWords} : IsEvidence w ↔ evidenceOk w = true :=
  evidenceOk_iff.symm
theorem isEvent_iff {w : ActWords} : IsEvent w ↔ actOk w = true := actOk_iff.symm
theorem isFinding_iff {w : UInt64} : IsFinding w ↔ findingOk w = true := findingOk_iff.symm
theorem isGrade_iff {w : UInt64} : IsGrade w ↔ gradeOk w = true := gradeOk_iff.symm

theorem update_raw (e : EvidenceWords) (x : ActWords) : UpdateRaw e x (update e x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' f rfl rfl
    exact update_values e' f
  all_goals try simp only [isEvidence_iff, isEvent_iff]
  all_goals unfold update
  all_goals cases evidenceOk e <;> cases actOk x <;> simp

theorem assess_raw (a : AirportWords) (f : UInt64) (e r : EvidenceWords) :
    AssessRaw a f e r (assess a f e r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro a' f' e' r' rfl rfl rfl rfl
    exact assess_values a' f' e' r'
  all_goals try simp only [isAirport_iff, isFinding_iff, isEvidence_iff]
  all_goals unfold assess
  all_goals cases airportOk a <;> cases findingOk f <;> cases evidenceOk e <;>
    cases evidenceOk r <;> simp
  all_goals split <;> simp

theorem combine_raw (g h : UInt64) : CombineRaw g h (combine g h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro g' h' rfl rfl
    exact combine_values g' h'
  all_goals try simp only [isGrade_iff]
  all_goals unfold combine
  all_goals cases gradeOk g <;> cases gradeOk h <;> simp

/-- Arbitrary words: every call returns results that `UpdateRaw`, `AssessRaw`, and `CombineRaw`
describe. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ e x, ∃ out, Updated mod env store e x out ∧ UpdateRaw e x out) ∧
    (∀ a f e r, ∃ out, Assessed mod env store a f e r out ∧ AssessRaw a f e r out) ∧
    ∀ g h, ∃ out, Combined mod env store g h out ∧ CombineRaw g h out

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun e x => ⟨_, updateCall env store e x, update_raw e x⟩,
    fun a f e r => ⟨_, assessCall env store a f e r, assess_raw a f e r⟩,
    fun g h => ⟨_, combineCall env store g h, combine_raw g h⟩⟩

/-! ## The host's calls over a history -/

/-- After the history `h`, the `assess` call for every finding `f` and keys `k` and `r` on the
evidence words of the specification returns the word of the specification's grade with code 0
when the finding fits, and the grade word 3 with code 6 otherwise. -/
def Grades (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Airport)
    (h : List Event) : Prop :=
  ∀ f k r, Assessed mod env store (encodeAirport a) (findingWord f)
    (encodeEvidence (Evidence.of h k)) (encodeEvidence (Evidence.of h r))
    (if fits f (Evidence.of h k) (Evidence.of h r) then (gradeWord (Graded a f h k r), 0)
     else (3, 6))

/-- The `update` calls for the key `k` and the events `fs`, oldest first, after the history `h`,
from the evidence words `e`: each call returns code 0 and the words of the specification's
evidence of `k` after the event, the next call starts from them, and the grades after each event
are the specification's. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Airport) (k : Key) :
    List Event → EvidenceWords → List Event → Prop
  | _, _, [] => True
  | h, e, f :: fs => ∃ e', Updated mod env store e (encodeAct f.act) (e', 0) ∧
      e' = encodeEvidence (Evidence.of (f :: h) k) ∧ Grades mod env store a (f :: h) ∧
      Calls mod env store a k (f :: h) e' fs

theorem grades (env : HostEnv Unit) (store : Store Unit) (a : Airport) (h : List Event) :
    Grades compiled.module env store a h := by
  intro f k r
  have u := assessCall env store (encodeAirport a) (findingWord f)
    (encodeEvidence (Evidence.of h k)) (encodeEvidence (Evidence.of h r))
  rw [assess_values] at u
  exact u

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (a : Airport) (k : Key) :
    ∀ h fs : List Event, Calls compiled.module env store a k h
      (encodeEvidence (Evidence.of h k)) fs
  | _, [] => trivial
  | h, f :: fs => by
    refine ⟨_, ?_, rfl, grades env store a (f :: h), calls_from env store a k (f :: h) fs⟩
    have u := updateCall env store (encodeEvidence (Evidence.of h k)) (encodeAct f.act)
    rwa [update_values, advance_of] at u

/-- For every airport, every key, and every history, oldest first, the host's `update` calls
from the key's blank words return code 0 and the specification's evidence words after every
event, and the `assess` calls give the specification's grades before the first event and after
every event. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (a : Airport) (k : Key) (fs : List Event),
    blankWords (encodeKey k) = encodeEvidence (Evidence.of [] k) ∧
    Grades mod env store a [] ∧ Calls mod env store a k [] (blankWords (encodeKey k)) fs

theorem series : Series compiled.module := fun env store a k fs => by
  have b : blankWords (encodeKey k) = encodeEvidence (Evidence.of [] k) := by
    rw [blankWords_encode, ← run_eq]
    rfl
  exact ⟨b, grades env store a [], b ▸ calls_from env store a k [] fs⟩

/-- The host's fold of `combine` over grade words, starting from 0. -/
def combineAll (gs : List UInt64) : UInt64 := gs.foldr (fun g acc => (combine g acc).1) 0

theorem combineAll_words (gs : List Grade) :
    combineAll (gs.map gradeWord) = gradeWord (Grade.worst gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [combineAll, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, combine_values]
    rfl

/-- The host's fold of `combine` over the `assess` replies for an inventory of keys, each with a
report key that fits, is the word of `Grade.worst` of the specification's grades. -/
theorem inventory_words (a : Airport) (f : Finding) (h : List Event) (ks : List (Key × Key))
    (fit : ∀ p ∈ ks, fits f (Evidence.of h p.1) (Evidence.of h p.2) = true) :
    combineAll (ks.map fun p =>
        (assess (encodeAirport a) (findingWord f) (runWords p.1 h) (runWords p.2 h)).1) =
      gradeWord (Grade.worst (ks.map fun p => Graded a f h p.1 p.2)) := by
  rw [← combineAll_words, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p mem
  rw [assess_spec, ite_eq_left (fit p mem)]
  rfl

/-! ## Examples on literal words -/

/-- The words of the storm in the scenario `Demos.ATC.Inspection.Cases.morning`: the host's
evidence words of the storm after the day's inspection and the storm's raise and judgment, the
`assess` call for its inspection, which returns the grade word 2 (pending), the `update` call
with the storm's lapse, the `assess` call afterwards, which returns 1 (failed), and an `update`
call with an event of another key, which returns the evidence unchanged. -/
theorem storm_words :
    let zero : ValuesWords := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let due : EvidenceWords := ⟨⟨2, 2, 0⟩, { zero with requires := 1 }, 1, 1, 0, 0, 0⟩
    let lapsed : EvidenceWords := ⟨⟨2, 2, 0⟩, { zero with requires := 1 }, 1, 0, 1, 0, 0⟩
    encodeAirport Cases.field = ⟨1, 2, 1⟩ ∧
    runWords Cases.storm (Cases.after Cases.morning) = due ∧
    assess ⟨1, 2, 1⟩ 0 due due = (2, 0) ∧
    encodeAct (Event.lapse Cases.storm).act = ⟨2, ⟨2, 2, 0⟩, 0, 0⟩ ∧
    update due ⟨2, ⟨2, 2, 0⟩, 0, 0⟩ = (lapsed, 0) ∧
    assess ⟨1, 2, 1⟩ 0 lapsed lapsed = (1, 0) ∧
    update due ⟨1, ⟨1, 1, 0⟩, 0, 0⟩ = (due, 0) := by
  decide +kernel

/-- The words of the notifications in `Demos.ATC.Inspection.Cases.snowDay`: the host's evidence
words of the slush report and of the two carriers' notifications after the scenario, and the
`assess` calls for the notification of the second carrier, which returns 1 (failed), for the
notification and the channel of the first, which return 0 (met), and for the notification of the
first with a report of the wrong kind, which returns the code 6. -/
theorem notification_words :
    let zero : ValuesWords := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let slush : EvidenceWords := ⟨⟨8, 8, 0⟩, zero, 1, 1, 0, 0, 0⟩
    let second : EvidenceWords := ⟨⟨17, 8, 2⟩,
      { zero with recipient := 1, available := 1, insufficient := 1 }, 1, 0, 1, 0, 0⟩
    let marks : ValuesWords :=
      { zero with
        content := 1
        retention := 1
        recipient := 1
        channel := 1
        available := 1
        insufficient := 1 }
    let first : EvidenceWords := ⟨⟨17, 8, 1⟩, marks, 1, 0, 0, 1, 0⟩
    runWords Cases.slush (Cases.after Cases.snowDay) = slush ∧
    runWords (Cases.short 2) (Cases.after Cases.snowDay) = second ∧
    runWords (Cases.short 1) (Cases.after Cases.snowDay) = first ∧
    assess ⟨1, 2, 1⟩ 19 second slush = (1, 0) ∧
    assess ⟨1, 2, 1⟩ 19 first slush = (0, 0) ∧
    assess ⟨1, 2, 1⟩ 13 first slush = (0, 0) ∧
    assess ⟨1, 2, 1⟩ 19 first first = (3, 6) ∧
    combine 0 1 = (1, 0) := by
  decide +kernel

/-- The scenario of the storm through the compiled calls: the host's `update` calls for the
storm's evidence over the scenario and the storm's lapse exist and agree with the specification
after every event, and the storm's inspection is pending before the lapse and failed after it. -/
theorem storm_run (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store Cases.field Cases.storm []
      (blankWords (encodeKey Cases.storm)) (Cases.morning ++ [.lapse Cases.storm]) ∧
    Graded Cases.field .inspection (Cases.after Cases.morning) Cases.storm Cases.storm =
      .pending ∧
    Graded Cases.field .inspection (Cases.after (Cases.morning ++ [.lapse Cases.storm]))
      Cases.storm Cases.storm = .failed := by
  obtain ⟨-, -, -, -, failed, -⟩ := Cases.unusual_after_daily
  obtain ⟨-, -, pending, -⟩ := Cases.unusual_after_daily
  rw [Cases.check_spec] at failed pending
  exact ⟨(series env store Cases.field Cases.storm _).2.2, pending, failed⟩

#print axioms updateCall
#print axioms assessCall
#print axioms combineCall
#print axioms interface
#print axioms behavior
#print axioms series
#print axioms combineAll_words
#print axioms inventory_words
#print axioms storm_words
#print axioms notification_words
#print axioms storm_run

end Demos.ATC.Inspection
