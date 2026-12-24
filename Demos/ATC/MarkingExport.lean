module

public import Demos.ATC.MarkingVerified
public import Verified.Call

@[expose] public section

/-! The exports of `atcMarking.wasm`.  Every export takes an identity word first and returns it
first, then a code.  Words are listed in host order.

| Export | Index | Arguments | Results |
|---|---|---|---|
| `observe` | 15 | id, state (3), query (6), report (7) | id, code, state (3) |
| `conclude` | 16 | id, state (3), entry lo, entry hi, complete | id, code, status |

The state words are `inverted`, `sure`, and `possible`.  The query words are the operation, the
airport, the strip, the point, and the entry interval's `lo` and `hi`.  The report words are the
tag (0 a turn, 1 a passage), the operation, the airport, the strip, the point, and the interval's
`lo` and `hi`.  The status is 1 met, 2 failed, 3 unknown, and 4 inconsistent.  Every call keeps the
store.  `Demos.ATC.Marking.Behavior` states each export on arbitrary words, and
`Demos.ATC.Marking.Series` states the calls of a host that folds `observe` over any finite list
of reports from zero words with one query and then calls `conclude`.

## Host assumptions

The theorems about the host's calls assume what `Series` states: the host starts from the zero
state, passes the same query words to every `observe` call and the same entry words to
`conclude`, passes each report's words with tag 0 for a turn and 1 for a passage, stores the
state that each call returns, and passes 1 as the completeness word only when it accepts the
record as complete.  The meaning of the answer for the airport rests on the assumptions of
`Demos.ATC.MarkingSpec`.  Identity words are arbitrary. -/

namespace Demos.ATC.Marking

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

def StateWords.list (s : StateWords) : List UInt64 := [s.inverted, s.sure, s.possible]

def QueryWords.list (q : QueryWords) : List UInt64 :=
  [q.operation, q.airport, q.strip, q.point, q.lo, q.hi]

def ReportWords.list (r : ReportWords) : List UInt64 :=
  [r.tag, r.operation, r.airport, r.strip, r.point, r.lo, r.hi]

def ObserveReply.list (r : ObserveReply) : List UInt64 := [r.id, r.code] ++ r.state.list

def ConcludeReply.list (r : ConcludeReply) : List UInt64 := [r.id, r.code, r.status]

/-! Calls. -/

theorem call_observe (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (s : StateWords)
    (q : QueryWords) (r : ReportWords) :
    Returned compiled.module env store 15 ([id] ++ s.list ++ q.list ++ r.list)
      (observe id s q r).list := by
  have h := compiled.observe.pure env store (id, s, q, r)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_conclude (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (s : StateWords)
    (lo hi complete : UInt64) :
    Returned compiled.module env store 16 ([id] ++ s.list ++ [lo, hi, complete])
      (conclude id s lo hi complete).list := by
  have h := compiled.conclude.pure env store (id, s, lo, hi, complete)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! Raw words. -/

/-- An indicator word. -/
def ind (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

/-- The report words match the query words: the operation, the airport, and the strip, and for
a passage the point. -/
def Matching (q : QueryWords) (r : ReportWords) : Prop :=
  r.operation = q.operation ∧ r.airport = q.airport ∧ r.strip = q.strip ∧
    (r.tag = 0 ∨ r.point = q.point)

instance (q : QueryWords) (r : ReportWords) : Decidable (Matching q r) := by
  unfold Matching
  infer_instance

/-- Each export on arbitrary words.  `observe` returns code 2 and the state as received when a
state word exceeds 1, code 1 and the state as received when the tag exceeds 1, and otherwise
code 0 and the flags: `inverted` when it was 1 or the report's interval is inverted, `sure` when
it was 1 or the report matches and ends before the entry interval begins, and `possible` when it
was 1 or the report matches and begins no later than the entry interval ends.  `conclude` returns
code 2 and status 0 when a state word or the completeness word exceeds 1, and otherwise status 4
when `inverted` is 1 or the entry interval is inverted, else 1 when `sure` is 1, else 2 when the
record is complete and `possible` is 0, else 3. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ id (s : StateWords) (q : QueryWords) (r : ReportWords),
      Returned mod env store 15 ([id] ++ s.list ++ q.list ++ r.list)
        (if s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 then
          if r.tag ≤ 1 then
            [id, 0, ind (s.inverted = 1 ∨ r.hi < r.lo),
              ind (s.sure = 1 ∨ (Matching q r ∧ r.hi < q.lo)),
              ind (s.possible = 1 ∨ (Matching q r ∧ r.lo ≤ q.hi))]
          else [id, 1] ++ s.list
        else [id, 2] ++ s.list)) ∧
    (∀ id (s : StateWords) (lo hi complete : UInt64),
      Returned mod env store 16 ([id] ++ s.list ++ [lo, hi, complete])
        (if s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 ∧ complete ≤ 1 then
          [id, 0, if s.inverted = 1 ∨ hi < lo then 4 else if s.sure = 1 then 1
            else if complete = 1 ∧ s.possible = 0 then 2 else 3]
        else [id, 2, 0]))

theorem isFlag_iff (w : UInt64) : isFlag w = true ↔ w ≤ 1 := by simp [isFlag]

theorem flag_iff (w : UInt64) : flag w = true ↔ w = 1 := by simp [flag]

theorem flag_cases {w : UInt64} (h : w ≤ 1) : w = 0 ∨ w = 1 := by
  have n := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.reduceToNat] at n
  have : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases this with e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (UInt64.toNat_inj.mp e)

theorem bit_ind {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) : bit b = ind p := by
  cases b <;> by_cases q : p <;> simp_all [bit, ind]

theorem sighting_turn (t : UInt64) : (sightingOf t == .turn) = decide (t = 0) := by
  unfold sightingOf
  by_cases z : t = 0 <;> simp [z]

theorem qualifies_words (q : QueryWords) (r : ReportWords) :
    (decodeReport r).qualifies (decodeQuery q) = true ↔ Matching q r := by
  simp only [Report.qualifies, decodeReport, decodeQuery, sighting_turn, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Matching, and_assoc]

theorem observe_raw (id : UInt64) (s : StateWords) (q : QueryWords) (r : ReportWords) :
    (observe id s q r).list =
      (if s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 then
        if r.tag ≤ 1 then
          [id, 0, ind (s.inverted = 1 ∨ r.hi < r.lo),
            ind (s.sure = 1 ∨ (Matching q r ∧ r.hi < q.lo)),
            ind (s.possible = 1 ∨ (Matching q r ∧ r.lo ≤ q.hi))]
        else [id, 1] ++ s.list
      else [id, 2] ++ s.list) := by
  have valid : stateValid s = true ↔ s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 := by
    simp only [stateValid, Bool.and_eq_true, isFlag_iff, and_assoc]
  unfold observe
  by_cases v : s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1
  · rw [ite_eq_left (valid.mpr v), ite_eq_left v]
    by_cases t : r.tag ≤ 1
    · rw [ite_eq_left t, ite_eq_left t]
      have m := qualifies_words q r
      simp only [ObserveReply.list, StateWords.list, encodeState, Acc.absorb, decodeState,
        List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
      refine ⟨bit_ind ?_, bit_ind ?_, bit_ind ?_⟩
      · simp only [Bool.or_eq_true, flag_iff, decide_eq_true_iff]
        exact Iff.rfl
      · simp only [Bool.or_eq_true, flag_iff, Bool.and_eq_true, m, decide_eq_true_iff]
        exact Iff.rfl
      · simp only [Bool.or_eq_true, flag_iff, Bool.and_eq_true, m, decide_eq_true_iff]
        exact Iff.rfl
    · rw [ite_eq_right t, ite_eq_right t]
      rfl
  · rw [ite_eq_right (fun x => v (valid.mp x)), ite_eq_right v]
    rfl

theorem conclude_raw (id : UInt64) (s : StateWords) (lo hi complete : UInt64) :
    (conclude id s lo hi complete).list =
      (if s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 ∧ complete ≤ 1 then
        [id, 0, if s.inverted = 1 ∨ hi < lo then 4 else if s.sure = 1 then 1
          else if complete = 1 ∧ s.possible = 0 then 2 else 3]
      else [id, 2, 0]) := by
  have valid : (stateValid s && isFlag complete) = true ↔
      s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 ∧ complete ≤ 1 := by
    simp only [stateValid, Bool.and_eq_true, isFlag_iff, and_assoc]
  unfold conclude
  by_cases v : s.inverted ≤ 1 ∧ s.sure ≤ 1 ∧ s.possible ≤ 1 ∧ complete ≤ 1
  · rw [ite_eq_left (valid.mpr v), ite_eq_left v]
    obtain ⟨x, y, z⟩ := s
    obtain ⟨a, b, c, d⟩ := v
    rcases flag_cases a with rfl | rfl <;> rcases flag_cases b with rfl | rfl <;>
      rcases flag_cases c with rfl | rfl <;> rcases flag_cases d with rfl | rfl <;>
      by_cases e : hi < lo <;>
      simp [ConcludeReply.list, Acc.finish, decodeState, flag, statusCode, e]
  · rw [ite_eq_right (fun x => v (valid.mp x)), ite_eq_right v]
    rfl

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun id s q r => ?_, fun id s lo hi complete => ?_⟩
  · have call := call_observe env store id s q r
    rw [observe_raw] at call
    exact call
  · have call := call_conclude env store id s lo hi complete
    rw [conclude_raw] at call
    exact call

/-! The host's calls over a record. -/

def tagOf : Sighting → UInt64
  | .turn => 0
  | .passage => 1

/-- The words of a report. -/
def reportWords (r : Report) : ReportWords :=
  ⟨tagOf r.sighting, r.operation, r.airport, r.strip, r.point, r.time.lo, r.time.hi⟩

/-- The words of a query. -/
def queryWords (q : Query) : QueryWords :=
  ⟨q.operation, q.airport, q.strip, q.point, q.entry.lo, q.entry.hi⟩

/-- The calls of `observe` over a list of reports, each on the state words that the previous call
returned, with the same query words. -/
def Observes (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (q : Query) :
    StateWords → List Report → StateWords → Prop
  | s, [], out => out = s
  | s, r :: rest, out =>
    (∀ i, Returned mod env store 15 ([i] ++ s.list ++ (queryWords q).list ++ (reportWords r).list)
      ([i, 0] ++ (encodeState (Acc.absorb q (decodeState s) r)).list)) ∧
    Observes mod env store q (encodeState (Acc.absorb q (decodeState s) r)) rest out

/-- End to end: for every query, every finite list of reports, and every completeness, the host
that folds `observe` over the reports from the zero state and then calls `conclude` receives code
0 at every call, and the status word of the specification's answer, which is unique. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (q : Query) (l : List Report) (complete : Bool),
    ∃ out, Observes mod env store q ⟨0, 0, 0⟩ l out ∧
      ∃ st, Answers q l complete st ∧ (∀ st', Answers q l complete st' → st' = st) ∧
        ∀ i, Returned mod env store 16 ([i] ++ out.list ++ [q.entry.lo, q.entry.hi, bit complete])
          [i, 0, statusCode st]

theorem decode_encode (a : Acc) : decodeState (encodeState a) = a := by
  obtain ⟨x, y, z⟩ := a
  cases x <;> cases y <;> cases z <;> rfl

theorem valid_encode (a : Acc) : stateValid (encodeState a) = true := by
  obtain ⟨x, y, z⟩ := a
  cases x <;> cases y <;> cases z <;> rfl

theorem decode_query (q : Query) : decodeQuery (queryWords q) = q := rfl

theorem decode_report (r : Report) : decodeReport (reportWords r) = r := by
  obtain ⟨s, o, a, st, p, t⟩ := r
  cases s <;> rfl

theorem observe_words (i : UInt64) (a : Acc) (q : Query) (r : Report) :
    observe i (encodeState a) (queryWords q) (reportWords r) =
      ⟨i, 0, encodeState (Acc.absorb q a r)⟩ := by
  have t : (reportWords r).tag ≤ 1 := by
    cases h : r.sighting <;> simp [reportWords, tagOf, h]
  unfold observe
  rw [ite_eq_left (valid_encode a), ite_eq_left t, decode_encode, decode_query, decode_report]

theorem observes (env : HostEnv Unit) (store : Store Unit) (q : Query) (l : List Report)
    (a : Acc) :
    Observes compiled.module env store q (encodeState a) l
      (encodeState (l.foldl (Acc.absorb q) a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons r rest ih =>
    refine ⟨fun i => ?_, ?_⟩
    · have call := call_observe env store i (encodeState a) (queryWords q) (reportWords r)
      rw [observe_words] at call
      rw [decode_encode]
      exact call
    · rw [decode_encode]
      exact ih _

theorem conclude_words (i : UInt64) (a : Acc) (entry : Interval) (complete : Bool) :
    conclude i (encodeState a) entry.lo entry.hi (bit complete) =
      ⟨i, 0, statusCode (Acc.finish entry a complete)⟩ := by
  have c : isFlag (bit complete) = true := by cases complete <;> rfl
  have f : flag (bit complete) = complete := by cases complete <;> rfl
  unfold conclude
  rw [ite_eq_left (by rw [valid_encode, c]; rfl), decode_encode, f]

theorem series : Series compiled.module := by
  intro env store q l complete
  refine ⟨_, observes env store q l {}, classify q l complete,
    (classify_iff q l complete _).mp rfl,
    fun st' a => ((classify_iff q l complete st').mpr a).symm, fun i => ?_⟩
  have call := call_conclude env store i (encodeState (l.foldl (Acc.absorb q) {})) q.entry.lo
    q.entry.hi (bit complete)
  rw [conclude_words] at call
  exact call

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "observe", 15), (0, "conclude", 16),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 15 ∧ mod.findExport "conclude" = some 16 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 17 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 7 .i64, List.replicate 3 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! Both answers, the tie, and an inverted interval. -/

namespace Examples

/-- Operation 7 on the runway of airport 1 and strip 4, point 8, entry between 100 and 110. -/
def query : Query := ⟨7, 1, 4, 8, ⟨100, 110⟩⟩

/-- The departure passed point 8 between 90 and 95. -/
def passed : Report := ⟨.passage, 7, 1, 4, 8, ⟨90, 95⟩⟩

/-- The departure passed point 8 between 120 and 130. -/
def later : Report := ⟨.passage, 7, 1, 4, 8, ⟨120, 130⟩⟩

/-- An entry and a turn both at exactly 100. -/
def tied : Query := ⟨7, 1, 4, 8, ⟨100, 100⟩⟩

def turnAt : Report := ⟨.turn, 7, 1, 4, 0, ⟨100, 100⟩⟩

/-- A report of another operation with an inverted interval. -/
def reversed : Report := ⟨.passage, 9, 1, 4, 8, ⟨5, 3⟩⟩

end Examples

open Examples in
/-- The calls and answers of four records.  A passage between 90 and 95 before an entry between
100 and 110 is met (status 1).  A passage between 120 and 130 is failed (status 2) for a complete
record and unknown (status 3) for an incomplete one.  A turn at exactly the entry's time 100 is
unknown for a complete record, since equal timestamps prove neither order.  An inverted interval
of another operation makes the record inconsistent (status 4). -/
theorem examples (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 15
      [201, 0, 0, 0, 7, 1, 4, 8, 100, 110, 1, 7, 1, 4, 8, 90, 95] [201, 0, 0, 1, 1] ∧
    Returned compiled.module env store 16 [202, 0, 1, 1, 100, 110, 1] [202, 0, 1] ∧
    Answers query [passed] true .met ∧
    Returned compiled.module env store 15
      [203, 0, 0, 0, 7, 1, 4, 8, 100, 110, 1, 7, 1, 4, 8, 120, 130] [203, 0, 0, 0, 0] ∧
    Returned compiled.module env store 16 [204, 0, 0, 0, 100, 110, 1] [204, 0, 2] ∧
    Answers query [later] true .failed ∧
    Returned compiled.module env store 16 [205, 0, 0, 0, 100, 110, 0] [205, 0, 3] ∧
    Answers query [later] false .unknown ∧
    Returned compiled.module env store 15
      [206, 0, 0, 0, 7, 1, 4, 8, 100, 100, 0, 7, 1, 4, 0, 100, 100] [206, 0, 0, 0, 1] ∧
    Returned compiled.module env store 16 [207, 0, 0, 1, 100, 100, 1] [207, 0, 3] ∧
    Answers tied [turnAt] true .unknown ∧
    Returned compiled.module env store 15 [208, 0, 0, 0, 7, 1, 4, 8, 100, 110, 1, 9, 1, 4, 8, 5, 3]
      [208, 0, 1, 0, 0] ∧
    Returned compiled.module env store 16 [209, 1, 0, 0, 100, 110, 1] [209, 0, 4] ∧
    Answers query [reversed] true .inconsistent := by
  have o1 := call_observe env store 201 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 7, 1, 4, 8, 90, 95⟩
  have c1 := call_conclude env store 202 ⟨0, 1, 1⟩ 100 110 1
  have o2 := call_observe env store 203 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 7, 1, 4, 8, 120, 130⟩
  have c2 := call_conclude env store 204 ⟨0, 0, 0⟩ 100 110 1
  have c3 := call_conclude env store 205 ⟨0, 0, 0⟩ 100 110 0
  have o4 := call_observe env store 206 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 100⟩ ⟨0, 7, 1, 4, 0, 100, 100⟩
  have c4 := call_conclude env store 207 ⟨0, 0, 1⟩ 100 100 1
  have o5 := call_observe env store 208 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 9, 1, 4, 8, 5, 3⟩
  have c5 := call_conclude env store 209 ⟨1, 0, 0⟩ 100 110 1
  rw [show (observe 201 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 7, 1, 4, 8, 90, 95⟩).list =
    [201, 0, 0, 1, 1] by decide] at o1
  rw [show (conclude 202 ⟨0, 1, 1⟩ 100 110 1).list = [202, 0, 1] by decide] at c1
  rw [show (observe 203 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 7, 1, 4, 8, 120, 130⟩).list =
    [203, 0, 0, 0, 0] by decide] at o2
  rw [show (conclude 204 ⟨0, 0, 0⟩ 100 110 1).list = [204, 0, 2] by decide] at c2
  rw [show (conclude 205 ⟨0, 0, 0⟩ 100 110 0).list = [205, 0, 3] by decide] at c3
  rw [show (observe 206 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 100⟩ ⟨0, 7, 1, 4, 0, 100, 100⟩).list =
    [206, 0, 0, 0, 1] by decide] at o4
  rw [show (conclude 207 ⟨0, 0, 1⟩ 100 100 1).list = [207, 0, 3] by decide] at c4
  rw [show (observe 208 ⟨0, 0, 0⟩ ⟨7, 1, 4, 8, 100, 110⟩ ⟨1, 9, 1, 4, 8, 5, 3⟩).list =
    [208, 0, 1, 0, 0] by decide] at o5
  rw [show (conclude 209 ⟨1, 0, 0⟩ 100 110 1).list = [209, 0, 4] by decide] at c5
  exact ⟨o1, c1, (classify_iff _ _ _ _).mp (by decide +kernel), o2, c2,
    (classify_iff _ _ _ _).mp (by decide +kernel), c3,
    (classify_iff _ _ _ _).mp (by decide +kernel), o4, c4,
    (classify_iff _ _ _ _).mp (by decide +kernel), o5, c5,
    (classify_iff _ _ _ _).mp (by decide +kernel)⟩

#print axioms call_observe
#print axioms call_conclude
#print axioms behavior
#print axioms series
#print axioms interface
#print axioms examples

end Demos.ATC.Marking
