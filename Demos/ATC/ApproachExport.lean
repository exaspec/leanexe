module

public import Demos.ATC.ApproachVerified
public import Demos.ATC.ApproachCases
public import Verified.Call

@[expose] public section

/-! The export `approach` of `atcApproach.wasm`: sixteen argument words and four result words,
with the meanings of `Demos/ATC/ApproachWords.lean`.  The call keeps the store.

The arguments, in host order: the addressed visit's key (airport, strip, aircraft, controller,
operation), its state word, the record's key in the same order, the mode, the act, and the
needs, says, and checks masks.  The results: the state word, the code, the failure word, and the
status word.

The theorems carry no premise on the host.  `Series` describes the calls of a host that does the
following, and its history then describes the visit.  The first item concerns the state word,
the second and third restate for the words the caller's obligations of
`Demos/ATC/ApproachSpec.lean`, and the fourth gives the host's handling of codes 0 and 6.

* It keeps one state word per visit key, 0 before the key's first call, including a new
  approach after a go-around and the visit after a runway change, and passes that word with
  every call addressed to the key, one call at a time.  After every call, whatever the code, it
  stores the returned state word as the key's word.
* It passes the records in the order in which the events occurred, each event once, with its
  true act and unaltered judgments, and with mode 1 only for an event that occurred.  A record's
  key words name the airport, the physical strip, the aircraft, the local controller, and the
  operation of the approach that the record describes, and an operation word belongs to one
  approach.  The theorems read the five words as the identifiers of `Demos.ATC.Approach.Visit`.
* It establishes the judgments of each record's masks for the time of the record, and it meets
  every other caller obligation of `Demos/ATC/ApproachSpec.lean`: one record for each act of a
  transmission, a reply to two visits recorded on each, the go-around instructions, the time of
  the exit requirements, `left` for the old visit after a runway change, the content of taxi
  directions and of a correct read back, the meaning of the exit, aligned, and no-reply records,
  the current LUAW and surveillance checks, including N JO 7110.807 when it applies, and the
  keeping of every reply.
* It treats code 0 as a record that was not recorded and resubmits a correct record before the
  next one, since the history of the theorems omits malformed calls.  It treats code 6 as a
  broken binding of an operation word, which needs reconciliation.

The state word carries no trace of its key, so the binding of words to keys is the host's: a
host that passes one key's word with another key, or that restarts a key at 0 in the middle of
a visit, gets results without an error and loses the visit's duties and evidence.  A host reads
a visit's current status word from a proposal, or from the reply to a record of another key
(codes 5 and 6).

A host may pass each visit's word every record of the interleaved stream, or only the records
of that visit: the word and every reply to the visit's own records are the same
(`final_filter`, `interleaved`).  Only the first way returns code 6 for a broken binding.  The
call accepts every state word below 2^45, including words that no history produces, and on such
a word it runs the typed monitor on the decoded flags (`Behavior`). -/

namespace Demos.ATC.Approach

open Wasm LeanExe.Pipeline

/-- The sixteen argument words in host order. -/
def arguments (visit : Key) (state : UInt64) (c : Call) : List Value :=
  [visit.airport, visit.strip, visit.aircraft, visit.controller, visit.operation, state,
    c.key.airport, c.key.strip, c.key.aircraft, c.key.controller, c.key.operation, c.mode, c.act,
    c.needs, c.says, c.checks].map Value.i64

/-- The four result words in host order: the state word, the code, the failure word, and the
status word. -/
def results (o : Out) : List Value := [o.state, o.code, o.failed, o.status].map Value.i64

/-- Every run of function 35 on the arguments returns `out` and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (visit : Key)
    (state : UInt64) (c : Call) (out : Out) : Prop :=
  Runs false env mod 35 store (arguments visit state c).reverse fun final vs =>
    final = store ∧ vs = (results out).reverse

theorem call (env : HostEnv Unit) (store : Store Unit) (visit : Key) (state : UInt64)
    (c : Call) : Returned compiled.module env store visit state c (answer visit state c) := by
  have h := compiled.approach.pure env store
    (visit, state, c.key, c.mode, c.act, c.needs, c.says, c.checks)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every word tuple.  The code is at most 6, the failure word is below 2^23, and the status word
is below 64.  Code 0 comes exactly with malformed words, and then the state word returns with zero
failure and status words.  A well-formed record of another key returns code 5 or 6, the state
word, a failure word of 0, and the status word of the decoded flags.  A well-formed record of the
addressed key runs the typed monitor on the decoded flags, for every state word below 2^45,
including words that no history produces.  For the word of any history, the next state word is
the word of that history with the call's record, and the reply has its `Meaning` on that
history. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (visit : Key) (state : UInt64) (c : Call),
    ∃ out, Returned mod env store visit state c out ∧
      out.code ≤ 6 ∧ out.failed < 8388608 ∧ out.status < 64 ∧
      (out.code = 0 ↔ ¬ WellFormed state c.mode c.act c.needs c.says c.checks) ∧
      (¬ WellFormed state c.mode c.act c.needs c.says c.checks → out = ⟨state, 0, 0, 0⟩) ∧
      (WellFormed state c.mode c.act c.needs c.says c.checks → c.key ≠ visit →
        out = ⟨state, if c.key.operation = visit.operation then 6 else 5, 0,
          (unpack state).status.word⟩) ∧
      (WellFormed state c.mode c.act c.needs c.says c.checks → c.key = visit →
        let s := unpack state
        let a := actOf c.act
        let j : Judgment := ⟨needsOf c.needs, saysOf c.says, checksOf c.checks⟩
        let f := assess s a j
        out = if c.mode = 1 then
            ⟨pack (next s a j f), if f.ok then 3 else 4, failedWord f, (next s a j f).status.word⟩
          else ⟨state, if f.ok then 1 else 2, failedWord f, s.status.word⟩) ∧
      ∀ h, pack (run visit.visit h) = state →
        out.state = pack (run visit.visit (h ++ c.record?.toList)) ∧ Meaning visit h c out

theorem behavior : Behavior compiled.module := by
  intro env store visit state c
  refine ⟨answer visit state c, call env store visit state c, ?_⟩
  have bounds := approach_bounds visit state c.key c.mode c.act c.needs c.says c.checks
  refine ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2, approach_malformed visit c.key,
    fun ok other => approach_other visit c.key ok other, fun ok same => ?_, fun h eq => ?_⟩
  · rw [answer, same]
    exact approach_addressed visit ok
  · subst eq
    exact answer_step visit h c

/-- A host passes the state word returned by one call to the next.  Each call keeps the store. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Key) :
    UInt64 → List Call → UInt64 → List Out → Prop
  | s, [], last, outs => last = s ∧ outs = []
  | s, c :: cs, last, outs =>
    ∃ out rest, outs = out :: rest ∧ Returned mod env store k s c out ∧
      Calls mod env store k out.state cs last rest

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (k : Key) (s : UInt64)
    (cs : List Call) :
    Calls compiled.module env store k s cs (cs.foldl (fun s c => (answer k s c).state) s)
      (outputsFrom k s cs) := by
  induction cs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih => exact ⟨_, _, rfl, call env store k s c, ih _⟩

/-- Every series of calls for one addressed key from the state word 0, of any length and with
records of any keys and malformed words interleaved.  The module's runs return `outputs`.  The
final state word is the word of the flags after the history of the well-formed records and holds
each of the specification's predicates on that history, and it depends only on the calls for the
key.  At every prefix, the state word after call `n` holds the predicates on the history through
call `n`, and the reply to call `n` has its `Meaning` on the history before it. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : Key) (cs : List Call),
    Calls mod env store k 0 cs (final k cs) (outputs k cs) ∧
      final k cs = pack (run k.visit (history cs)) ∧
      Represents k.visit (history cs) (unpack (final k cs)) ∧
      final k (cs.filter fun c => c.key = k) = final k cs ∧
      ∀ (n : Nat) (lt : n < cs.length),
        let out := (outputs k cs)[n]'(by rw [outputs_length]; exact lt)
        out.state = pack (run k.visit (history (cs.take (n + 1)))) ∧
          Represents k.visit (history (cs.take (n + 1))) (unpack out.state) ∧
          Meaning k (history (cs.take n)) cs[n] out

theorem series_calls : Series compiled.module := by
  intro env store k cs
  refine ⟨calls_from env store k 0 cs, final_eq k cs, ?_, final_filter k cs,
    fun n lt => series k cs n lt⟩
  rw [final_eq, (pack_spec _).1]
  exact run_represents _ _

/-- An observed landing clearance that names the runway, with separation and the LUAW, wake, and
geometry checks, an observed threshold passage with separation, and a proposed touchdown. -/
def landingCalls (k : Key) : List Call :=
  [⟨k, 1, 0, 0, 3, 29⟩, ⟨k, 1, 17, 0, 0, 32⟩, ⟨k, 0, 18, 0, 0, 0⟩]

/-- The same clearance, then a proposed touchdown with no threshold passage. -/
def shortCalls (k : Key) : List Call := [⟨k, 1, 0, 0, 3, 29⟩, ⟨k, 0, 18, 0, 0, 0⟩]

/-- The judgments of `landingCalls` decoded: the clearance, the threshold passage, and the
touchdown. -/
def clearJ : Judgment := ⟨needsOf 0, saysOf 3, checksOf 29⟩
def thresholdJ : Judgment := ⟨needsOf 0, saysOf 0, checksOf 32⟩
def plainJ : Judgment := ⟨needsOf 0, saysOf 0, checksOf 0⟩

/-- Nonvacuous runs of the module for every key.  The module records the clearance and the
threshold passage with code 3 and endorses the proposed touchdown with code 1, and it refuses a
touchdown with no threshold passage before it with code 2 and failure bit 16, `crossed`.  The
codes follow from the specification's `permitted_clear_iff`, `permitted_threshold_iff`, and
`permitted_touchdown_iff`: on the history of the clearance, a clearance is in force and no
threshold passage was observed, and on the history with the threshold passage the touchdown is
permitted. -/
theorem landing_runs (env : HostEnv Unit) (store : Store Unit) (k : Key) :
    Calls compiled.module env store k 0 (landingCalls k) (final k (landingCalls k))
        (outputs k (landingCalls k)) ∧
      Calls compiled.module env store k 0 (shortCalls k) (final k (shortCalls k))
        (outputs k (shortCalls k)) ∧
      Permitted (history ((landingCalls k).take 2)) k.visit .touchdown plainJ ∧
      Cleared (history ((shortCalls k).take 1)) k.visit ∧
      ¬ Crossed (history ((shortCalls k).take 1)) k.visit ∧
      ¬ Permitted (history ((shortCalls k).take 1)) k.visit .touchdown plainJ ∧
      ((outputs k (landingCalls k))[0]'(by simp [outputs_length, landingCalls])).code = 3 ∧
      ((outputs k (landingCalls k))[1]'(by simp [outputs_length, landingCalls])).code = 3 ∧
      ((outputs k (landingCalls k))[2]'(by simp [outputs_length, landingCalls])).code = 1 ∧
      ((outputs k (shortCalls k))[1]'(by simp [outputs_length, shortCalls])).code = 2 ∧
      bitAt ((outputs k (shortCalls k))[1]'(by simp [outputs_length, shortCalls])).failed 16 =
        1 := by
  obtain ⟨ran, -, -, -, at_⟩ := series_calls env store k (landingCalls k)
  obtain ⟨ran', -, -, -, at'⟩ := series_calls env store k (shortCalls k)
  have r0 : ((landingCalls k)[0]'(by simp [landingCalls])).record? =
      some ⟨k.visit, .observe, .clear, clearJ⟩ := by
    simp [landingCalls, Call.record?, actOf, clearJ]
  have r1 : ((landingCalls k)[1]'(by simp [landingCalls])).record? =
      some ⟨k.visit, .observe, .threshold, thresholdJ⟩ := by
    simp [landingCalls, Call.record?, actOf, thresholdJ]
  have r2 : ((landingCalls k)[2]'(by simp [landingCalls])).record? =
      some ⟨k.visit, .propose, .touchdown, plainJ⟩ := by
    simp [landingCalls, Call.record?, actOf, plainJ]
  have s1 : ((shortCalls k)[1]'(by simp [shortCalls])).record? =
      some ⟨k.visit, .propose, .touchdown, plainJ⟩ := by
    simp [shortCalls, Call.record?, actOf, plainJ]
  have h1 : history ((landingCalls k).take 1) = [] ++ [⟨k.visit, .observe, .clear, clearJ⟩] := by
    simp [landingCalls, history, Call.record?, actOf, clearJ]
  have h2 : history ((landingCalls k).take 2) =
      ([] ++ [⟨k.visit, .observe, .clear, clearJ⟩]) ++
        [⟨k.visit, .observe, .threshold, thresholdJ⟩] := by
    simp [landingCalls, history, Call.record?, actOf, clearJ, thresholdJ]
  have g1 : history ((shortCalls k).take 1) = [] ++ [⟨k.visit, .observe, .clear, clearJ⟩] := by
    simp [shortCalls, history, Call.record?, actOf, clearJ]
  have cleared1 : Cleared ([] ++ [⟨k.visit, .observe, .clear, clearJ⟩]) k.visit :=
    cleared_concat.mpr (.inl ⟨⟨⟨rfl, rfl, by simp⟩, rfl⟩, by simp [Spent]⟩)
  have cleared2 : Cleared (([] ++ [⟨k.visit, .observe, .clear, clearJ⟩]) ++
      [⟨k.visit, .observe, .threshold, thresholdJ⟩]) k.visit :=
    cleared_concat.mpr (.inr ⟨cleared1, by simp [Seen, SeenIf]⟩)
  have clearOk : Permitted (history ((landingCalls k).take 0)) k.visit .clear clearJ := by
    rw [permitted_clear_iff]
    refine ⟨by simp [history, Spent], rfl, rfl, by decide, by decide, by decide, by decide, ?_,
      .inl rfl, rfl, rfl, rfl⟩
    simp [history, AlignmentDue, AlignInform, AlignControl, Demos.ATC.Depart.Since]
  have thresholdOk :
      Permitted (history ((landingCalls k).take 1)) k.visit .threshold thresholdJ := by
    rw [h1, permitted_threshold_iff]
    exact ⟨.inl cleared1, rfl⟩
  have touchOk : Permitted (history ((landingCalls k).take 2)) k.visit .touchdown plainJ := by
    rw [h2, permitted_touchdown_iff]
    refine ⟨cleared2, ?_, ?_⟩
    · simp [GoAround, Seen]
    · exact ⟨⟨k.visit, .observe, .threshold, thresholdJ⟩, by simp, rfl, rfl, by simp⟩
  have uncrossed : ¬ Crossed (history ((shortCalls k).take 1)) k.visit := by
    rw [g1]
    simp [Crossed, Seen]
  have touchNo : ¬ Meets (history ((shortCalls k).take 1)) k.visit plainJ .touchdown .crossed :=
    uncrossed
  have no : ¬ Permitted (history ((shortCalls k).take 1)) k.visit .touchdown plainJ :=
    fun p => touchNo (p .crossed)
  have m0 := (at_ 0 (by simp [landingCalls])).2.2
  have m1 := (at_ 1 (by simp [landingCalls])).2.2
  have m2 := (at_ 2 (by simp [landingCalls])).2.2
  have n1 := (at' 1 (by simp [shortCalls])).2.2
  refine ⟨ran, ran', touchOk, by rw [g1]; exact cleared1, uncrossed, no, ?_, ?_, ?_, ?_, ?_⟩
  · rw [code_of_meaning m0 r0 rfl, ite_eq_left rfl, ite_eq_left clearOk]
  · rw [code_of_meaning m1 r1 rfl, ite_eq_left rfl, ite_eq_left thresholdOk]
  · rw [code_of_meaning m2 r2 rfl, ite_eq_right (by simp), ite_eq_left touchOk]
  · rw [code_of_meaning n1 s1 rfl, ite_eq_right (by simp), ite_eq_right no]
  · simp only [Meaning, s1, ite_true] at n1
    exact (n1.2.2.2.2.1 .crossed).mpr touchNo

/-- The runway 4 sequence of `Demos/ATC/ApproachCases.lean` as one interleaved stream of raw
calls. -/
def stream : List Call := Cases.runway4Sequence.map Cases.toCall

/-- The runway 4 sequence through the module's runs, for each of the three keys over the whole
interleaved stream.  The raw calls decode to the sequence's records.  The codes are those that
the specification's predicates give.  After the stream, B's and C's visits are released, A's is
inconclusive with the re-evaluation due, and only B's carries evidence: its acknowledgment of
the hold short, which failed `readback`. -/
theorem runway4_runs (env : HostEnv Unit) (store : Store Unit) :
    history stream = Cases.runway4Sequence ∧
      Calls compiled.module env store Cases.kA 0 stream (final Cases.kA stream)
        (outputs Cases.kA stream) ∧
      Calls compiled.module env store Cases.kB 0 stream (final Cases.kB stream)
        (outputs Cases.kB stream) ∧
      Calls compiled.module env store Cases.kC 0 stream (final Cases.kC stream)
        (outputs Cases.kC stream) ∧
      (outputs Cases.kA stream).map (·.code) =
        [5, 5, 5, 5, 5, 5, 3, 3, 2, 3, 3, 5, 5, 5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
          5, 5, 5, 5] ∧
      (outputs Cases.kB stream).map (·.code) =
        [3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 3, 3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5,
          5, 5, 5, 5] ∧
      (outputs Cases.kC stream).map (·.code) =
        [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 3, 3, 3, 3, 3,
          3, 3, 3, 3] ∧
      [final Cases.kA stream, final Cases.kB stream, final Cases.kC stream] =
        [1542, 4398046511676, 572] ∧
      Cases.Inconclusive (history stream) Cases.kA.visit ∧
      Released (history stream) Cases.kB.visit ∧ Released (history stream) Cases.kC.visit ∧
      Failed (history stream) Cases.kB.visit .readback ∧
      ¬ Evidence (history stream) Cases.kA.visit ∧ ¬ Evidence (history stream) Cases.kC.visit ∧
      (unpack (final Cases.kA stream)).status = ⟨false, false, false, true, false, false⟩ ∧
      (unpack (final Cases.kB stream)).status = ⟨false, false, false, false, true, true⟩ ∧
      (unpack (final Cases.kC stream)).status = ⟨false, false, false, false, true, false⟩ := by
  refine ⟨by decide +kernel, calls_from env store _ 0 stream, calls_from env store _ 0 stream,
    calls_from env store _ 0 stream, ?_⟩
  decide +kernel

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "approach", 35),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "approach" = some 35 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[35]? =
      some ⟨List.replicate 16 .i64, List.replicate 4 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store visit state c, Returned mod env store visit state c (answer visit state c)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call
#print axioms behavior
#print axioms series_calls
#print axioms landing_runs
#print axioms runway4_runs
#print axioms interface

end Demos.ATC.Approach
