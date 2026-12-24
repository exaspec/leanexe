module

public import Demos.ATC.DepartVerified
public import Verified.Call

@[expose] public section

/-! The export `depart` of `atcDepart.wasm`: twelve argument words and eleven result words, with
the meanings of `Demos/ATC/DepartWords.lean`.  The call keeps the store.

The theorems carry no premise on the host.  `Series` describes the calls of a host that does the
following, and its history then describes the visit.  The first item concerns the state word.
The second and third restate for the words the caller's obligations of
`Demos/ATC/DepartSpec.lean`, which also defines an exit, and the fourth gives the host's
handling of codes 0 and 6.

* It keeps one state word per visit key, 0 before the key's first call, and passes that word
  with every call addressed to the key, one call at a time.  After every call, whatever the
  code, it stores the returned state word as the key's word.  Codes 0, 5, and 6 return the word
  unchanged.
* It passes the records in the order in which the events occurred, each event once, with its
  true act and unaltered judgments, and with mode 1 only for an event that occurred.  Every
  transmission and observed movement of each visit appears.  A record's key words name the
  airport, the physical strip, the aircraft, and the operation of the attempt that the record
  describes.  An operation key belongs to one aircraft and one runway, and each attempt has a
  fresh key.  The theorems read the four words as the identifiers of `Demos.ATC.Depart.Visit`.
* It establishes the judgments of each record's mask for the time of the record, and the source
  of each observation.
* It treats code 0 as a record that was not recorded and resubmits a correct record before the
  next one, since the history of the theorems omits malformed calls.  It treats code 6 as a
  broken binding of an operation key, which needs reconciliation.

A host may pass each visit's word every record of the interleaved stream, or only the records
of that visit: the word and every reply to the visit's own records are the same
(`final_filter`, `interleaved`).  Only the first way returns code 6 for a broken binding.
Separation distances, wake intervals, timing, the issuance clauses of line up and wait, and
guards shared by several visits of a runway belong to other modules. -/

namespace Demos.ATC.Depart

open Wasm LeanExe.Pipeline

/-- The twelve argument words in host order: the addressed visit's key, its state word, the
record's key, mode, act, and mask. -/
def arguments (visit : Key) (state : UInt64) (c : Call) : List Value :=
  [visit.airport, visit.strip, visit.aircraft, visit.operation, state, c.key.airport,
    c.key.strip, c.key.aircraft, c.key.operation, c.mode, c.act, c.mask].map Value.i64

/-- The eleven result words in host order: the state word, the code, and the grades of
`fresh`, `separation`, `outstanding`, `reason`, `need`, `safety`, `entry`, `authority`, and
`conflict`. -/
def results (out : UInt64 × UInt64 × Grades) : List Value :=
  [out.1, out.2.1, out.2.2.fresh, out.2.2.separation, out.2.2.outstanding, out.2.2.reason,
    out.2.2.need, out.2.2.safety, out.2.2.entry, out.2.2.authority, out.2.2.conflict].map
    Value.i64

/-- Every run of function 20 on the arguments returns `out` and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (visit : Key)
    (state : UInt64) (c : Call) (out : UInt64 × UInt64 × Grades) : Prop :=
  Runs false env mod 20 store (arguments visit state c).reverse fun final vs =>
    final = store ∧ vs = (results out).reverse

theorem call (env : HostEnv Unit) (store : Store Unit) (visit : Key) (state : UInt64)
    (c : Call) : Returned compiled.module env store visit state c (answer visit state c) := by
  have h := compiled.depart.pure env store (visit, state, c.key, c.mode, c.act, c.mask)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every word tuple.  The code is at most 6 and every grade at most 2.  Code 0 comes exactly
with malformed words, and then the state word returns with nine zero grades.  For well-formed
words the state word is the word of some history of the addressed visit, and for every such
history the next state word is the word of that history with the call's record, and the reply
has its `Meaning` on that history, including a record of another key. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (visit : Key) (state : UInt64) (c : Call),
    ∃ out, Returned mod env store visit state c out ∧
      out.2.1 ≤ 6 ∧ (∀ t, out.2.2.get t ≤ 2) ∧
      (out.2.1 = 0 ↔ ¬ WellFormed state c.mode c.act c.mask) ∧
      (¬ WellFormed state c.mode c.act c.mask → out = (state, 0, Grades.none)) ∧
      (WellFormed state c.mode c.act c.mask →
        (∃ h, pack (run visit.visit h) = state) ∧
        ∀ h, pack (run visit.visit h) = state →
          out.1 = pack (run visit.visit (h ++ c.record?.toList)) ∧ Meaning visit h c out)

theorem behavior : Behavior compiled.module := by
  intro env store visit state c
  refine ⟨answer visit state c, call env store visit state c, ?_⟩
  have bounds := depart_bounds visit state c.key c.mode c.act c.mask
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, depart_malformed visit c.key, fun ok => ?_⟩
  refine ⟨(stateOk_history visit.visit state).mp ok.1, fun h eq => ?_⟩
  subst eq
  exact answer_step visit h c

/-- A host passes the state word returned by one call to the next.  Each call keeps the store. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Key) :
    UInt64 → List Call → UInt64 → List (UInt64 × UInt64 × Grades) → Prop
  | s, [], last, outs => last = s ∧ outs = []
  | s, c :: cs, last, outs =>
    ∃ out rest, outs = out :: rest ∧ Returned mod env store k s c out ∧
      Calls mod env store k out.1 cs last rest

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (k : Key) (s : UInt64)
    (cs : List Call) :
    Calls compiled.module env store k s cs (cs.foldl (fun s c => (answer k s c).1) s)
      (outputsFrom k s cs) := by
  induction cs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih => exact ⟨_, _, rfl, call env store k s c, ih _⟩

/-- Every series of calls for one addressed key from the state word 0, of any length and with
records of any keys interleaved.  The module's runs return `outputs`.  The final state word is
the word of the flags after the history of the well-formed records and holds each of the
specification's predicates on that history, and it depends only on the calls for the key.  At
every prefix, the state word after call `n` holds the predicates on the history through call
`n`, and the reply to call `n` has its `Meaning` on the history before it. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : Key) (cs : List Call),
    Calls mod env store k 0 cs (final k cs) (outputs k cs) ∧
      final k cs = pack (run k.visit (history cs)) ∧
      Represents k.visit (history cs) (unpack (final k cs)) ∧
      final k (cs.filter fun c => c.key = k) = final k cs ∧
      ∀ (n : Nat) (lt : n < cs.length),
        let out := (outputs k cs)[n]'(by rw [outputs_length]; exact lt)
        stateOk out.1 = true ∧ Represents k.visit (history (cs.take (n + 1))) (unpack out.1) ∧
          Meaning k (history (cs.take n)) cs[n] out

theorem series_calls : Series compiled.module := by
  intro env store k cs
  refine ⟨calls_from env store k 0 cs, final_eq k cs, ?_, final_filter k cs,
    fun n lt => series k cs n lt⟩
  rw [final_eq, (pack_spec _).1]
  exact run_represents _ _

/-- An observed takeoff clearance with separation, then a proposed roll with separation. -/
def departureCalls (k : Key) : List Call := [⟨k, 1, 1, 1⟩, ⟨k, 0, 4, 1⟩]

/-- An observed takeoff clearance with separation, then a proposed line up and wait. -/
def conflictCalls (k : Key) : List Call := [⟨k, 1, 1, 1⟩, ⟨k, 0, 0, 0⟩]

/-- Nonvacuous runs for every key.  The module records an observed takeoff clearance with code 3
and endorses a proposed roll with separation with code 1, and it withholds a proposed line up and
wait over that clearance with code 2 and the grade 2 for `conflict`.  The codes follow from the
specification's `permitted_clear_iff`, `departure_possible`, and `lineUp_over_clearance`. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) (k : Key) :
    Calls compiled.module env store k 0 (departureCalls k) (final k (departureCalls k))
        (outputs k (departureCalls k)) ∧
      ((outputs k (departureCalls k))[0]'(by simp [outputs_length, departureCalls])).2.1 = 3 ∧
      ((outputs k (departureCalls k))[1]'(by simp [outputs_length, departureCalls])).2.1 = 1 ∧
      Calls compiled.module env store k 0 (conflictCalls k) (final k (conflictCalls k))
        (outputs k (conflictCalls k)) ∧
      ((outputs k (conflictCalls k))[1]'(by simp [outputs_length, conflictCalls])).2.1 = 2 ∧
      ((outputs k (conflictCalls k))[1]'(by simp [outputs_length, conflictCalls])).2.2.conflict =
        2 := by
  obtain ⟨ran, -, -, -, at_⟩ := series_calls env store k (departureCalls k)
  obtain ⟨ran', -, -, -, at'⟩ := series_calls env store k (conflictCalls k)
  have clearRec : ((departureCalls k)[0]'(by simp [departureCalls])).record? =
      some ⟨k.visit, .observe, .clear, judgmentOf 1⟩ := by
    simp [departureCalls, Call.record?, actOf]
  have rollRec : ((departureCalls k)[1]'(by simp [departureCalls])).record? =
      some ⟨k.visit, .propose, .roll, judgmentOf 1⟩ := by
    simp [departureCalls, Call.record?, actOf]
  have lineRec : ((conflictCalls k)[1]'(by simp [conflictCalls])).record? =
      some ⟨k.visit, .propose, .lineUp, judgmentOf 0⟩ := by
    simp [conflictCalls, Call.record?, actOf]
  have first : history ((departureCalls k).take 1) =
      [⟨k.visit, .observe, .clear, judgmentOf 1⟩] := by
    simp [departureCalls, history, Call.record?, actOf]
  have first' : history ((conflictCalls k).take 1) =
      [⟨k.visit, .observe, .clear, judgmentOf 1⟩] := by
    simp [conflictCalls, history, Call.record?, actOf]
  have clearOk : Permitted (history ((departureCalls k).take 0)) k.visit .clear (judgmentOf 1) := by
    rw [permitted_clear_iff]
    simp [history, Spent, Conflict, judgmentOf]
  have rollOk : Permitted (history ((departureCalls k).take 1)) k.visit .roll (judgmentOf 1) := by
    rw [first]
    exact departure_possible (h := []) (by simp [Spent]) (by simp [Conflict]) (judgmentOf 1)
      (judgmentOf 1) (by simp [judgmentOf])
  have active : ClearanceActive [⟨k.visit, .observe, .clear, judgmentOf 1⟩] k.visit :=
    ⟨[], _, [], rfl, ⟨rfl, rfl, by simp⟩, by simp⟩
  have lineNo :
      ¬ Permitted (history ((conflictCalls k).take 1)) k.visit .lineUp (judgmentOf 0) := by
    rw [first']
    exact (lineUp_over_clearance active (judgmentOf 0)).2.1
  have m0 := (at_ 0 (by simp [departureCalls])).2.2
  have m1 := (at_ 1 (by simp [departureCalls])).2.2
  have m1' := (at' 1 (by simp [conflictCalls])).2.2
  refine ⟨ran, ?_, ?_, ran', ?_, ?_⟩
  · rw [code_of_meaning m0 clearRec rfl, ite_eq_left rfl, ite_eq_left clearOk]
  · rw [code_of_meaning m1 rollRec rfl, ite_eq_right (by simp), ite_eq_left rollOk]
  · rw [code_of_meaning m1' lineRec rfl, ite_eq_right (by simp), ite_eq_right lineNo]
  · simp only [Meaning, lineRec, ite_true] at m1'
    have grade := (m1'.2.2.2 .conflict).2.2
    have meets : ¬ Meets (history ((conflictCalls k).take 1)) k.visit (judgmentOf 0) .lineUp
        .conflict := by
      rw [first']
      simpa [Meets] using active
    exact grade.mpr ⟨by simp [Applies], meets⟩

/-- The departure of April 17, 2024 at John F. Kennedy International Airport with the abstract
key `k` and no judgment established: the proposed and the transmitted takeoff clearance at
16:45:50 EDT, the roll at 16:46:10, and the reported rejected takeoff at 16:46:15. -/
def jfkCalls (k : Key) : List Call := [⟨k, 0, 1, 0⟩, ⟨k, 1, 1, 0⟩, ⟨k, 1, 4, 0⟩, ⟨k, 1, 5, 0⟩]

/-- A rejected takeoff has no test, so it is permitted. -/
theorem permitted_reject (h : List Record) (v : Visit) (j : Judgment) :
    Permitted h v .reject j :=
  fun t => by cases t <;> trivial

/-- The departure of April 17, 2024 for every key, through the module's runs.  The refused
proposal gets code 2, the transmitted clearance is recorded without endorsement (code 4), the
roll is recorded without endorsement (code 4) with takeoff authority and failed separation, and
the rejected takeoff is recorded (code 3).  Afterwards the state word holds outstanding
occupancy and no clearance in force, as the specification's predicates on the history say. -/
theorem jfk_runs (env : HostEnv Unit) (store : Store Unit) (k : Key) :
    Calls compiled.module env store k 0 (jfkCalls k) (final k (jfkCalls k))
        (outputs k (jfkCalls k)) ∧
      ((outputs k (jfkCalls k))[0]'(by simp [outputs_length, jfkCalls])).2.1 = 2 ∧
      ((outputs k (jfkCalls k))[1]'(by simp [outputs_length, jfkCalls])).2.1 = 4 ∧
      ((outputs k (jfkCalls k))[2]'(by simp [outputs_length, jfkCalls])).2.1 = 4 ∧
      ((outputs k (jfkCalls k))[3]'(by simp [outputs_length, jfkCalls])).2.1 = 3 ∧
      ((outputs k (jfkCalls k))[2]'(by simp [outputs_length, jfkCalls])).2.2.authority = 1 ∧
      ((outputs k (jfkCalls k))[2]'(by simp [outputs_length, jfkCalls])).2.2.separation = 2 ∧
      Occupied (history (jfkCalls k)) k.visit ∧ ¬ ClearanceActive (history (jfkCalls k)) k.visit ∧
      (unpack (final k (jfkCalls k))).occupied = true ∧
      (unpack (final k (jfkCalls k))).clearance = false := by
  obtain ⟨ran, -, rep, -, at_⟩ := series_calls env store k (jfkCalls k)
  have unsep : (judgmentOf 0).separated = false ∧ (judgmentOf 0).assured = false := by
    simp [judgmentOf]
  have h1 : history ((jfkCalls k).take 1) =
      [⟨k.visit, .propose, .clear, judgmentOf 0⟩] := by
    simp [jfkCalls, history, Call.record?, actOf]
  have h2 : history ((jfkCalls k).take 2) =
      [⟨k.visit, .propose, .clear, judgmentOf 0⟩, ⟨k.visit, .observe, .clear, judgmentOf 0⟩] := by
    simp [jfkCalls, history, Call.record?, actOf]
  have h4 : history (jfkCalls k) =
      [⟨k.visit, .propose, .clear, judgmentOf 0⟩, ⟨k.visit, .observe, .clear, judgmentOf 0⟩,
        ⟨k.visit, .observe, .roll, judgmentOf 0⟩] ++
        [⟨k.visit, .observe, .reject, judgmentOf 0⟩] := by
    simp [jfkCalls, history, Call.record?, actOf]
  have r0 : ((jfkCalls k)[0]'(by simp [jfkCalls])).record? =
      some ⟨k.visit, .propose, .clear, judgmentOf 0⟩ := by
    simp [jfkCalls, Call.record?, actOf]
  have r1 : ((jfkCalls k)[1]'(by simp [jfkCalls])).record? =
      some ⟨k.visit, .observe, .clear, judgmentOf 0⟩ := by
    simp [jfkCalls, Call.record?, actOf]
  have r2 : ((jfkCalls k)[2]'(by simp [jfkCalls])).record? =
      some ⟨k.visit, .observe, .roll, judgmentOf 0⟩ := by
    simp [jfkCalls, Call.record?, actOf]
  have r3 : ((jfkCalls k)[3]'(by simp [jfkCalls])).record? =
      some ⟨k.visit, .observe, .reject, judgmentOf 0⟩ := by
    simp [jfkCalls, Call.record?, actOf]
  have noClear (h : List Record) : ¬ Permitted h k.visit .clear (judgmentOf 0) := by
    rw [permitted_clear_iff]
    simp [unsep.1, unsep.2]
  have noRoll (h : List Record) : ¬ Permitted h k.visit .roll (judgmentOf 0) :=
    assurance_insufficient (judgmentOf 0) unsep.1
  have m0 := (at_ 0 (by simp [jfkCalls])).2.2
  have m1 := (at_ 1 (by simp [jfkCalls])).2.2
  have m2 := (at_ 2 (by simp [jfkCalls])).2.2
  have m3 := (at_ 3 (by simp [jfkCalls])).2.2
  have auth : RollAuthority
      [⟨k.visit, .propose, .clear, judgmentOf 0⟩, ⟨k.visit, .observe, .clear, judgmentOf 0⟩]
      k.visit := by
    refine ⟨⟨[⟨k.visit, .propose, .clear, judgmentOf 0⟩], _, [], rfl, ⟨rfl, rfl, by simp⟩,
      by simp⟩, ?_, ?_⟩
    · simp [Spent, Seen]
    · rintro ⟨b, y, z, eq, ⟨⟨_, _, mem⟩, _⟩, _⟩
      have : y ∈ ([⟨k.visit, .propose, .clear, judgmentOf 0⟩,
          ⟨k.visit, .observe, .clear, judgmentOf 0⟩] : List Record) := by
        rw [eq]
        simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp at mem
  have off : ¬ ClearanceActive (history (jfkCalls k)) k.visit := by
    rw [h4]
    have := (no_roll_after (t := [])
      (h := [⟨k.visit, .propose, .clear, judgmentOf 0⟩, ⟨k.visit, .observe, .clear, judgmentOf 0⟩,
        ⟨k.visit, .observe, .roll, judgmentOf 0⟩])
      (c := ⟨k.visit, .observe, .reject, judgmentOf 0⟩) ⟨rfl, rfl, by simp⟩ (by simp)).1
    simpa using this
  have occ : Occupied (history (jfkCalls k)) k.visit := by
    rw [h4]
    exact movement_occupies .reject (by simp) (judgmentOf 0)
  refine ⟨ran, (code_cases m0 r0 rfl).2.1 rfl (noClear _),
    (code_cases m1 r1 rfl).2.2.2 rfl (noClear _), (code_cases m2 r2 rfl).2.2.2 rfl (noRoll _),
    (code_cases m3 r3 rfl).2.2.1 rfl (permitted_reject _ _ _), ?_, ?_, occ, off,
    rep.occupied.mpr occ, ?_⟩
  · have g := m2
    simp only [Meaning, r2, ite_true] at g
    rw [h2] at g
    exact (g.2.2.2 .authority).2.1.mpr ⟨by simp [Applies], auth⟩
  · have g := m2
    simp only [Meaning, r2, ite_true] at g
    exact (g.2.2.2 .separation).2.2.mpr ⟨by simp [Applies], by simp [Meets, unsep.1]⟩
  · cases hc : (unpack (final k (jfkCalls k))).clearance
    · rfl
    · exact absurd (rep.clearance.mp hc) off

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "depart", 20),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "depart" = some 20 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 12 .i64, List.replicate 11 .i64⟩ ∧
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
#print axioms nonvacuous_runs
#print axioms jfk_runs
#print axioms interface

end Demos.ATC.Depart
