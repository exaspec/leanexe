module

public import Demos.ATC.TaxiVerified
public import Demos.ATC.TaxiHost
public import Demos.ATC.TaxiCases
public import Verified.Call

@[expose] public section

/-! The calls of `atcTaxi.wasm`.  `call` and `issueCall` state each export's run on every argument
vector.  `Behavior` states the results on arbitrary words, `Series` the end-to-end agreement of
sequences of calls with the independent specification, `Issuance` the agreement of the issuance
calls with `Clears`, and `Interface` the module's exports, types, and initial store. -/

namespace Demos.ATC.Taxi

open Wasm LeanExe.Pipeline

def Words.list (w : Words) : List UInt64 :=
  [w.number, w.taken, w.present, w.crossed, w.due, w.dueRevision, w.dueOrdinal, w.clock, w.count,
    w.verdict, w.index]

def Lookup.list (k : Lookup) : List UInt64 :=
  [k.aircraft, k.kind, k.target, k.airport, k.strip, k.point, k.valid]

def Entry.list (e : Entry) : List UInt64 :=
  [e.tag, e.aircraft, e.time, e.first, e.second, e.flag, e.airport, e.strip, e.point, e.closed,
    e.grant, e.holder, e.revision, e.ordinal, e.grantAirport, e.grantStrip, e.grantPoint, e.source]

def Issue.list (x : Issue) : List UInt64 :=
  [x.issued, x.position, x.size, x.holder, x.revision, x.ordinal, x.airport, x.strip, x.point,
    x.aircraft, x.current, x.routed, x.routeAirport, x.routeStrip, x.routePoint, x.priorKnown,
    x.prior, x.ownKnown, x.own, x.approved, x.approval, x.previousAirport, x.previousStrip,
    x.measured, x.distance]

/-- The 36 argument words of `taxi` in host order: the state, the lookup, and the record. -/
def arguments (w : Words) (k : Lookup) (e : Entry) : List Value :=
  (w.list ++ k.list ++ e.list).map Value.i64

/-- The 12 result words of `taxi` in host order: the state and the reply. -/
def results (out : Words × UInt64) : List Value := (out.1.list ++ [out.2]).map Value.i64

/-- Every run of function 11 returns `out` and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (w : Words)
    (k : Lookup) (e : Entry) (out : Words × UInt64) : Prop :=
  Runs false env mod 11 store (arguments w k e).reverse fun final vs =>
    final = store ∧ vs = (results out).reverse

/-- Every run of function 12 returns `code` and keeps the store. -/
def Checked (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (x : Issue)
    (code : UInt64) : Prop :=
  Runs false env mod 12 store (x.list.map Value.i64).reverse fun final vs =>
    final = store ∧ vs = [.i64 code]

theorem call (env : HostEnv Unit) (store : Store Unit) (w : Words) (k : Lookup) (e : Entry) :
    Returned compiled.module env store w k e (taxi w k e) := by
  have h := compiled.taxi.pure env store (w, k, e)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem issueCall (env : HostEnv Unit) (store : Store Unit) (x : Issue) :
    Checked compiled.module env store x (issue x) := by
  have h := compiled.issue.pure env store x
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- What a call returns on arbitrary words (`taxi_raw`). -/
def Raw (w : Words) (k : Lookup) (e : Entry) (out : Words × UInt64) : Prop :=
  (out.2 = 2 ↔ ¬ (w.canonical = true ∧ k.inRange = true)) ∧
  (out.2 = 3 ↔ w.canonical = true ∧ k.inRange = true ∧ w.full) ∧
  (out.2 = 1 ↔ w.canonical = true ∧ k.inRange = true ∧ ¬ w.full ∧ e.wellFormed = false) ∧
  (out.2 = 0 ↔ w.canonical = true ∧ k.inRange = true ∧ ¬ w.full ∧ e.wellFormed = true) ∧
  (2 ≤ out.2 → out.1 = w) ∧
  (out.2 ≤ 1 → out.1.count = w.count + 1 ∧ out.1.canonical = true) ∧
  (out.2 ≤ 1 → w.verdict ≠ 0 → out.1 = { w with count := w.count + 1 }) ∧
  (out.2 = 1 → w.verdict = 0 → out.1 = { w with verdict := 9, index := w.count, count := w.count + 1 })

/-- The conditions under which `issue` returns 0 (`issue_eq_zero`). -/
def Issue.Accepted (x : Issue) : Prop :=
  (x.routed ≤ 1 ∧ x.priorKnown ≤ 1 ∧ x.ownKnown ≤ 1 ∧ x.approved ≤ 1 ∧ x.measured ≤ 1) ∧
  x.position < x.size ∧ (x.holder = x.aircraft ∧ x.revision = x.current) ∧
  (x.routed = 1 ∧ x.airport = x.routeAirport ∧ x.strip = x.routeStrip ∧ x.point = x.routePoint) ∧
  (0 < x.position ∨ x.ordinal = 0 ∨ x.priorKnown = 1 ∧ x.prior < x.issued) ∧
  (x.ownKnown = 0 ∨ x.issued < x.own) ∧
  (x.size < 2 ∨ x.approved = 1 ∧ x.approval < x.issued) ∧
  (x.position = 0 ∨ ¬ (x.previousAirport = x.airport ∧ x.previousStrip = x.strip) ∧
    x.measured = 1 ∧ x.distance ≤ 1300)

/-- Arbitrary words: every call of `taxi` returns results that meet `Raw`, and, on canonical words
with no counter at the largest word and an aircraft that the lookup names, the view step on the
record that the entry denotes.  From words that denote a monitor, with a faithful lookup, a call
computes the source step.  Every call of `issue` returns a code of at most 9 that is 0 exactly
when its checks pass. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ w k e, ∃ out, Returned mod env store w k e out ∧ Raw w k e out ∧
      ∀ (c : Config) (routes : Nat → List Routing.Step × Routing.Vertex), w.canonical = true →
        k.inRange = true → c.aircraft = ⟨k.aircraft.toNat⟩ → ¬ w.full →
        out.1.view c = (w.view c).step c k.ahead (decide (k.valid = 1)) (e.decode routes)) ∧
    (∀ (c : Config) (routes : Nat → List Routing.Step × Routing.Vertex) (m : Monitor) w k e,
      w.canonical = true → w.view c = m.view → m.count + 1 < 2 ^ 64 → m.taken ≤ m.count →
      m.crossed ≤ m.taken → Faithful c m k (e.decode routes) →
      ∃ out, Returned mod env store w k e out ∧ out.1.canonical = true ∧
        out.1.view c = (step c m (e.decode routes)).view ∧
        out.2 = if e.wellFormed then 0 else 1) ∧
    (∀ x, ∃ code, Checked mod env store x code ∧ code ≤ 9 ∧ (code = 0 ↔ x.Accepted))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun w k e => ⟨_, call env store w k e, taxi_raw w k e, fun c routes hw hk ha hf => ?_⟩,
    fun c routes m w k e hw hv hn ht hx hfa => ⟨_, call env store w k e, taxi_step hw hv hn ht hx hfa⟩,
    fun x => ⟨_, issueCall env store x, issue_le x, issue_eq_zero x⟩⟩
  have hn : w.count ≠ top := fun h => hf (.inl h)
  have ht : w.taken ≠ top := fun h => hf (.inr (.inl h))
  have hx : w.crossed ≠ top := fun h => hf (.inr (.inr h))
  exact (taxi_view hw hk ha hn ht hx).1

/-- The host's calls from the words `w`: each call returns the next words and a reply, and the next
call starts from the returned words. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    Words → List (Entry × Lookup) → Words → List UInt64 → Prop
  | w, [], last, rs => last = w ∧ rs = []
  | w, (e, k) :: xs, last, rs => ∃ out rest, rs = out.2 :: rest ∧
      Returned mod env store w k e out ∧ Calls mod env store out.1 xs last rest

def Words.replies (w : Words) : List (Entry × Lookup) → List UInt64
  | [] => []
  | (e, k) :: xs => (taxi w k e).2 :: (taxi w k e).1.replies xs

theorem calls_feed (env : HostEnv Unit) (store : Store Unit) (w : Words)
    (xs : List (Entry × Lookup)) :
    Calls compiled.module env store w xs (w.feed xs) (w.replies xs) := by
  induction xs generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨e, k⟩ := x
    exact ⟨taxi w k e, _, rfl, call env store w k e, ih _⟩

theorem replies_append (w : Words) (xs : List (Entry × Lookup)) (x : Entry × Lookup) :
    w.replies (xs ++ [x]) = w.replies xs ++ [(taxi (w.feed xs) x.2 x.1).2] := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append, Words.replies, Words.feed, ih]

/-- Under a faithful host, each reply is 0 for a well-formed entry and 1 for a malformed one. -/
theorem replies_run (c : Config) (routes : Nat → List Routing.Step × Routing.Vertex)
    {origin : UInt64} (ho : c.origin = ⟨origin.toNat⟩) (xs : List (Entry × Lookup))
    (small : xs.length < 2 ^ 64) (faithful : Faithfully c routes xs) :
    (initialWords origin).replies xs = xs.map fun x => if x.1.wellFormed then 0 else 1 := by
  induction xs using snoc_induction with
  | nil => rfl
  | snoc xs x ih =>
    have hlen : xs.length + 1 < 2 ^ 64 := by simpa using small
    have prefix_ : Faithfully c routes xs := fun i y hy => by
      have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hy).1
      have := faithful i y (by rw [List.getElem?_append_left hi]; exact hy)
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi)] at this
    have last := faithful xs.length x (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at last
    obtain ⟨hw, hv⟩ := feed_run c routes ho xs (by omega) prefix_
    obtain ⟨hc, ht, hx⟩ := run_counts c (records routes xs)
    have hlen' : (records routes xs).length = xs.length := List.length_map _
    rw [replies_append, ih (by omega) prefix_, List.map_append, List.map_singleton,
      (taxi_step hw hv (by omega) ht hx last).2.2]

/-- End to end.  For any configuration whose origin the initial words name: (1) any host calls
with faithful lookups, fewer than `2 ^ 64` of them, return canonical words that denote the monitor
of the records that the entries denote, with the status that `Judged` assigns to those records and
a reply of 0 or 1 for each well-formed or malformed entry; (2) for every history of the independent
specification whose values fit in words and whose revisions agree with the host's binding, the
reference host's calls do the same for that history. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (c : Config)
    (routes : Nat → List Routing.Step × Routing.Vertex) (origin : UInt64),
    c.origin = ⟨origin.toNat⟩ →
    (∀ xs : List (Entry × Lookup), xs.length < 2 ^ 64 → Faithfully c routes xs →
      ∃ last replies, Calls mod env store (initialWords origin) xs last replies ∧
        last.canonical = true ∧ last.view c = (run c (records routes xs)).view ∧
        Judged c (records routes xs) (statusOf last.verdict last.index) ∧
        replies = xs.map fun x => if x.1.wellFormed then 0 else 1) ∧
    (Bound c routes → ∀ rs : List Record, rs.length < 2 ^ 64 → (∀ x ∈ rs, x.Fits routes) →
      ∃ last replies, Calls mod env store (initialWords origin)
          (hostCalls c routes (initialWords origin) (rs.map Record.entry)) last replies ∧
        last.canonical = true ∧ last.view c = (run c rs).view ∧
        Judged c rs (statusOf last.verdict last.index))

theorem series : Series compiled.module := by
  intro env store c routes origin ho
  refine ⟨fun xs small faithful => ?_, fun bound rs small fits => ?_⟩
  · obtain ⟨h1, h2⟩ := feed_run c routes ho xs small faithful
    exact ⟨_, _, calls_feed env store _ xs, h1, h2, feed_judged c routes ho xs small faithful,
      replies_run c routes ho xs small faithful⟩
  · obtain ⟨h1, h2, h3⟩ := history_words c routes ho bound rs small fits
    exact ⟨_, _, calls_feed env store _ _, h1, h2, h3⟩

/-- The issuance calls of a clearance log: each call returns `issue` of its words, and all return
0 exactly when the log meets `Clears`; a complete log meets `Cleared` exactly when they all return
0 and it names as many crossings as the route has. -/
def Issuance (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (aircraft current : UInt64) (site : Site)
    (done : List Nat) (log : List Clearance) (points : List Point),
    Within site done 0 log points →
    (∀ x ∈ issueCalls aircraft current site done 0 log points,
      Checked mod env store x (issue x)) ∧
    ((∀ x ∈ issueCalls aircraft current site done 0 log points, issue x = 0) ↔
      Clears site done 0 log points) ∧
    (Cleared site done log points ↔
      (∀ x ∈ issueCalls aircraft current site done 0 log points, issue x = 0) ∧
        (log.flatMap Clearance.points).length = points.length)

theorem issuance : Issuance compiled.module :=
  fun env store aircraft current site done log points fits =>
    ⟨fun x _ => issueCall env store x, issueCalls_iff aircraft current site done 0 log points fits,
      cleared_iff aircraft current site done log points fits⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "taxi", 11), (0, "issue", 12),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "taxi" = some 11 ∧ mod.findExport "issue" = some 12 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 36 .i64, List.replicate 12 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 25 .i64, [.i64]⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store w k e, Returned mod env store w k e (taxi w k e)) ∧
    ∀ env store x, Checked mod env store x (issue x)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call, issueCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Runs of the fixture through words -/

/-- The host's binding for the fixture of `Demos.ATC.Taxi.Cases`: revision 1 is the route across
K and J to the gate. -/
def Cases.routes (n : Nat) : List Routing.Step × Routing.Vertex :=
  if n = 1 then (Cases.route, Cases.gate) else ([], Cases.ramp)

/-- The words that the reference host's calls reach for a history of the fixture. -/
def Cases.words (rs : List Record) : Words :=
  (initialWords 1).feed (hostCalls Cases.config Cases.routes (initialWords 1) (rs.map Record.entry))

/-- Through words: the complete trip ends tracking on revision 1 after its five steps with no
report due, and the turn toward J deviates at its first mismatched segment, the target at
record 1. -/
theorem fixture_words :
    (Cases.words Cases.trip).verdict = 0 ∧ (Cases.words Cases.trip).number = 1 ∧
      (Cases.words Cases.trip).taken = 5 ∧ (Cases.words Cases.trip).due = 0 ∧
      (Cases.words Cases.trip).count = 8 ∧
      (Cases.words Cases.towardJ).verdict = Reason.target.code ∧
      (Cases.words Cases.towardJ).index = 1 := by
  decide +kernel

#print axioms call
#print axioms issueCall
#print axioms fixture_words
#print axioms behavior
#print axioms series
#print axioms issuance
#print axioms interface

end Demos.ATC.Taxi
