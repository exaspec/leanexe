module

public import Demos.ATC.IssuedVerified
public import Demos.ATC.IssuedHost
public import Verified.Call

@[expose] public section

/-! The exports of `atcIssued.wasm`: `observe` at function 9 takes the state word and the tag
word and returns the next state word and a code, `unresolved` at function 10 takes a state
word and returns its indicator, and `strip` at function 12 takes the accumulator, the airport
and strip words of the proposed grant, and one slot's airport, strip, and state words, and
returns the next accumulator.  Function 13, `closeStop`, checks a stop report against the
two open indicators and the authority's slot.  Every call keeps the store. -/

namespace Demos.ATC.Issued

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

/-- Every run of function `k` returns words that meet `P` and keeps the store. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args : List UInt64) (P : List UInt64 → Prop) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ res, vs = (res.map Value.i64).reverse ∧ P res

theorem answers_of {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit} {k : Nat}
    {args res : List UInt64} {P : List UInt64 → Prop} (ran : Returned mod env store k args res)
    (hp : P res) : Answers mod env store k args P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, res, hv, hp⟩

theorem call_observe (env : HostEnv Unit) (store : Store Unit) (state tag : UInt64) :
    Returned compiled.module env store 9 [state, tag]
      [(observe state tag).1, (observe state tag).2] := by
  have h := compiled.observe.pure env store (state, tag)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_unresolved (env : HostEnv Unit) (store : Store Unit) (state : UInt64) :
    Returned compiled.module env store 10 [state] [unresolved state] := by
  have h := compiled.unresolved.pure env store state
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_strip (env : HostEnv Unit) (store : Store Unit)
    (acc airport runway slotAirport slotRunway state : UInt64) :
    Returned compiled.module env store 12 [acc, airport, runway, slotAirport, slotRunway, state]
      [strip acc airport runway slotAirport slotRunway state] := by
  have h := compiled.strip.pure env store (acc, airport, runway, slotAirport, slotRunway, state)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_closeStop (env : HostEnv Unit) (store : Store Unit)
    (key before after tag episode aircraft operation : UInt64) :
    Returned compiled.module env store 13 [key, before, after, tag, episode, aircraft, operation]
      [closeStop key before after tag episode aircraft operation] := by
  have h := compiled.closeStop.pure env store (key, before, after, tag, episode, aircraft, operation)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- The calls of the strip test: one call of `strip` per slot, in the table's order, each on
the accumulator that the previous call returned. -/
def Folds (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (airport runway : UInt64) : UInt64 → Slots → UInt64 → Prop
  | acc, [], out => out = acc
  | acc, s :: rest, out =>
    Returned mod env store 12
        [acc, airport, runway, s.binding.airport, s.binding.strip, s.state]
        [strip acc airport runway s.binding.airport s.binding.strip s.state] ∧
      Folds mod env store airport runway
        (strip acc airport runway s.binding.airport s.binding.strip s.state) rest out

theorem folds (env : HostEnv Unit) (store : Store Unit) (airport runway : UInt64) (t : Slots)
    (acc : UInt64) :
    Folds compiled.module env store airport runway acc t
      (t.foldl (fun acc s => strip acc airport runway s.binding.airport s.binding.strip s.state)
        acc) := by
  induction t generalizing acc with
  | nil => rfl
  | cons s rest ih => exact ⟨call_strip env store _ _ _ _ _ _, ih _⟩

/-- Raw words.  `observe` returns code 2 exactly for an invalid state word, code 1 exactly for
a valid state word and a tag above 10, both with the state word as received, and code 0 with
the next valid state word otherwise.  `unresolved` returns 2 exactly for an invalid word and
otherwise the visit's flag.  The strip test over any slot table returns 2 when some state word
is invalid, else 1 when a slot with the airport and strip words holds an unresolved visit,
else 0.  On the packed state of a history, `observe` adds the tag's fact and `unresolved`
answers `Demos.ATC.Issued.Open`. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ state tag, Answers mod env store 9 [state, tag] fun res => ∃ word code,
      res = [word, code] ∧ (code = 2 ↔ valid state = false) ∧
        (code = 1 ↔ valid state = true ∧ 10 < tag) ∧ (code = 0 ↔ valid state = true ∧ tag ≤ 10) ∧
        (code ≠ 0 → word = state) ∧
        (code = 0 → word = pack (next (unpack state) (factOf tag)) ∧ valid word = true)) ∧
    (∀ state, Answers mod env store 10 [state] fun res => ∃ word, res = [word] ∧
      (word = 2 ↔ valid state = false) ∧
      (valid state = true → (word = 1 ↔ (unpack state).unresolved = true) ∧
        (word = 0 ↔ (unpack state).unresolved = false))) ∧
    (∀ acc airport runway slotAirport slotRunway state,
      Answers mod env store 12 [acc, airport, runway, slotAirport, slotRunway, state] fun res =>
        ∃ word, res = [word] ∧
          (∀ k, word ≤ k ↔
            acc ≤ k ∧ slotCode airport runway slotAirport slotRunway state ≤ k) ∧
          (slotCode airport runway slotAirport slotRunway state = 2 ↔ valid state = false) ∧
          (slotCode airport runway slotAirport slotRunway state = 1 ↔ valid state = true ∧
            slotAirport = airport ∧ slotRunway = runway ∧ (unpack state).unresolved = true)) ∧
    (∀ (t : Slots) (airport runway : UInt64),
      Folds mod env store airport runway 0 t
        (if ∃ s ∈ t, valid s.state = false then 2
         else if ∃ s ∈ t, s.binding.airport = airport ∧ s.binding.strip = runway ∧
           (unpack s.state).unresolved = true then 1
         else 0)) ∧
    (∀ {κ : Type} [DecidableEq κ] (v : Visit κ) (h : List (Event κ)) (tag : UInt64),
      tag ≤ 10 → Returned mod env store 9 [pack (replay v h), tag]
        [pack (replay v (h ++ [⟨v, factOf tag⟩])), 0]) ∧
    (∀ {κ : Type} [DecidableEq κ] (v : Visit κ) (h : List (Event κ)),
      Returned mod env store 10 [pack (replay v h)] [if Open h v then 1 else 0]) ∧
    (∀ (s : Authority.Book UInt64) (v : Visit UInt64) (h : List (Event UInt64))
        (x : Shared.Slot), x.read = some (s.slots v.runway) →
      Answers mod env store 13 [v.key, dueAt v h, dueAt v (h ++ [⟨v, .stopReport⟩]),
        x.tag, x.episode, x.aircraft, x.operation] fun res =>
        (res = [1] ↔ s.slots v.runway = some (.crossing v.key) ∧ StopReady v h))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun state tag => ?_, fun state => ?_, fun acc airport runway sa sr state => ?_,
    fun t airport runway => ?_, fun v h tag low => ?_, fun v h => ?_, fun s v h x stored => ?_⟩
  · refine answers_of (call_observe env store state tag) ⟨_, _, rfl, ?_⟩
    exact observe_spec state tag
  · refine answers_of (call_unresolved env store state) ⟨_, rfl, ?_⟩
    exact unresolved_spec state
  · refine answers_of (call_strip env store acc airport runway sa sr state) ⟨_, rfl, ?_, ?_, ?_⟩
    · exact fun k => strip_le_iff acc airport runway sa sr state k
    · exact (slotCode_spec airport runway sa sr state).1
    · exact (slotCode_spec airport runway sa sr state).2.1
  · have f := folds env store airport runway t 0
    rw [← Slots.fold, fold_eq] at f
    exact f
  · have c := call_observe env store (pack (replay v h)) tag
    rw [observe_replay v h low] at c
    exact c
  · have c := call_unresolved env store (pack (replay v h))
    rw [unresolved_replay v h] at c
    exact c

  · apply answers_of (call_closeStop env store _ _ _ _ _ _ _)
    simpa only [List.cons.injEq, and_true] using closeStop_history s v h x stored

/-- A host command: an addressed observation, a query of one visit, or a request to the shared
authority with the airport and strip words of the strip that a grant names. -/
inductive Command (ι : Type) where
  | observe (b : Binding) (tag : UInt64)
  | query (b : Binding)
  | request (q : Authority.Request ι) (airport runway : UInt64)

/-- The words of a request name the strip of its grant. -/
def Command.Bound {ι : Type} (c : Authority.Setup ι) : Command ι → Prop
  | .request q airport runway => ∀ r u, q.change c = .grant r u → r = runwayOf airport runway
  | _ => True

/-- Each call reads the words that the earlier calls left.  The joint stream `xs` holds the
requests and the events of the observations so far.  Observations call `observe` and save
the result for code 0.  A query calls `unresolved`.  A grant runs the strip test over the
whole table, the reply `guarded` of the authority's answer and the verdict is the joint
answer, and the host saves the shared export's results exactly for the requests that the
joint stream forwards.  At the end the words represent the slot table of the evidence. -/
def Calls {ι : Type} [DecidableEq ι] (mod : Wasm.Module) (env : HostEnv Unit)
    (store : Store Unit) (c : Authority.Setup ι) :
    Slots → List (Input ι UInt64) → List (Command ι) → Prop
  | t, xs, [] => Slots.Represents t (events xs)
  | t, xs, .observe b tag :: rest =>
    Returned mod env store 9 [Slots.state t b, tag]
        [pack (replay b.visit (events xs ++ eventOf b tag)), if tag ≤ 10 then 0 else 1] ∧
      Calls mod env store c
        (Slots.apply t b (pack (replay b.visit (events xs ++ eventOf b tag)),
          if tag ≤ 10 then 0 else 1))
        (xs ++ (eventOf b tag).map .evidence) rest
  | t, xs, .query b :: rest =>
    Returned mod env store 10 [Slots.state t b] [if Open (events xs) b.visit then 1 else 0] ∧
      Calls mod env store c t xs rest
  | t, xs, .request q airport runway :: rest =>
    (∀ r u, q.change c = .grant r u →
      Folds mod env store airport runway 0 t
          (if Occupied (events xs) (runwayOf airport runway) then 1 else 0) ∧
        guarded (Authority.answer c (execute c xs).book q)
            (if Occupied (events xs) (runwayOf airport runway) then 1 else 0) =
          answer c (execute c xs) q ∧
        (answer c (execute c xs) q = .ok ↔
          Authority.Allows c (Authority.ledger c (forwarded c xs)) q ∧
            ¬ Occupied (events xs) (runwayOf airport runway)) ∧
        forwarded c (xs ++ [.request q]) =
          if Occupied (events xs) (runwayOf airport runway) then forwarded c xs
          else forwarded c xs ++ [q]) ∧
      ((∀ r u, q.change c ≠ .grant r u) →
        guarded (Authority.answer c (execute c xs).book q) 0 = answer c (execute c xs) q ∧
          forwarded c (xs ++ [.request q]) = forwarded c xs ++ [q]) ∧
      Calls mod env store c t (xs ++ [.request q]) rest

theorem calls_from {ι : Type} [DecidableEq ι] (env : HostEnv Unit) (store : Store Unit)
    (c : Authority.Setup ι) (t : Slots) (xs : List (Input ι UInt64)) (cmds : List (Command ι))
    (rep : Slots.Represents t (events xs)) (bound : ∀ x ∈ cmds, x.Bound c) :
    Calls compiled.module env store c t xs cmds := by
  induction cmds generalizing t xs with
  | nil => exact rep
  | cons x rest ih =>
    have later : ∀ y ∈ rest, y.Bound c := fun y mem => bound y (.tail _ mem)
    cases x with
    | observe b tag =>
      obtain ⟨out, next⟩ := rep.step b tag
      refine ⟨?_, ?_⟩
      · have call := call_observe env store (Slots.state t b) tag
        rw [out] at call
        exact call
      · rw [← out]
        apply ih _ _ _ later
        rw [events_evidence]
        exact next
    | query b =>
      refine ⟨?_, ih t xs rep later⟩
      have call := call_unresolved env store (Slots.state t b)
      have word : unresolved (Slots.state t b) = if Open (events xs) b.visit then 1 else 0 := by
        rw [rep.state_eq, unresolved_replay]
      rw [word] at call
      exact call
    | request q airport runway =>
      refine ⟨fun r u grant => ?_,
        fun none => ⟨guarded_nongrant c xs none, forwarded_nongrant c xs none⟩, ?_⟩
      · have strip_ := bound _ (.head _) r u grant
        subst strip_
        have f := folds env store airport runway t 0
        rw [← Slots.fold, rep.verdict] at f
        have reply := guarded_grant c xs rep grant
        have saved := forwarded_fold c xs rep grant
        rw [rep.verdict] at reply saved
        refine ⟨f, reply, ?_, ?_⟩
        · rw [answer_iff, grant]
          rfl
        · rw [saved]
          by_cases o : Occupied (events xs) (runwayOf airport runway) <;> simp [o]
      · apply ih _ _ _ later
        rw [request_events]
        exact rep

/-- End to end: for every finite list of host commands whose request words name the strips
of their grants, the calls from the empty table meet `Calls`. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (env : HostEnv Unit) (store : Store Unit)
    (c : Authority.Setup ι) (cmds : List (Command ι)),
    (∀ x ∈ cmds, x.Bound c) → Calls mod env store c [] [] cmds

theorem series : Series compiled.module :=
  fun env store c cmds bound => calls_from env store c [] [] cmds represents_nil bound

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "observe", 9), (0, "unresolved", 10),
    (0, "strip", 12), (0, "closeStop", 13), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 9 ∧ mod.findExport "unresolved" = some 10 ∧
    mod.findExport "strip" = some 12 ∧ mod.findExport "closeStop" = some 13 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? = some ⟨[.i64], [.i64]⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 6 .i64, [.i64]⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 7 .i64, [.i64]⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store state tag,
      Returned mod env store 9 [state, tag] [(observe state tag).1, (observe state tag).2]) ∧
    (∀ env store state, Returned mod env store 10 [state] [unresolved state]) ∧
    (∀ env store acc airport runway slotAirport slotRunway state,
      Returned mod env store 12 [acc, airport, runway, slotAirport, slotRunway, state]
        [strip acc airport runway slotAirport slotRunway state]) ∧
    (∀ env store key before after tag episode aircraft operation,
      Returned mod env store 13 [key, before, after, tag, episode, aircraft, operation]
        [closeStop key before after tag episode aircraft operation])

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call_observe, call_unresolved, call_strip, call_closeStop⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call_observe
#print axioms call_unresolved
#print axioms call_strip
#print axioms call_closeStop
#print axioms behavior
#print axioms series
#print axioms interface

end Demos.ATC.Issued
