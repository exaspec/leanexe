module

public import Demos.ATC.SharedVerified
public import Demos.ATC.SharedHost
public import Verified.Call

@[expose] public section

namespace Demos.ATC.Shared

open Wasm LeanExe.Pipeline
open Demos.ATC.Stream (Fields)

/-- The 30 argument words in host order. -/
def arguments (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (episode : UInt64) (x : Slot) : List Value :=
  ([site, active] ++ p.words ++ [state, op, condition] ++ w.words ++
    [episode, x.tag, x.episode, x.aircraft, x.operation]).map Value.i64

/-- The six result words in host order: state, reply, and the slot's four words. -/
def results (out : UInt64 × UInt64 × Slot) : List Value :=
  [out.1, out.2.1, out.2.2.tag, out.2.2.episode, out.2.2.aircraft, out.2.2.operation].map
    Value.i64

/-- Every run of function 22 returns results that meet `P` and keeps the store. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (episode : UInt64) (x : Slot) (P : UInt64 × UInt64 × Slot → Prop) : Prop :=
  Runs false env mod 22 store (arguments site active p state op condition w episode x).reverse
    fun final vs => final = store ∧ ∃ out, vs = (results out).reverse ∧ P out

def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (episode : UInt64) (x : Slot) (out : UInt64 × UInt64 × Slot) : Prop :=
  Runs false env mod 22 store (arguments site active p state op condition w episode x).reverse
    fun final vs => final = store ∧ vs = (results out).reverse

theorem call (env : HostEnv Unit) (store : Store Unit) (site active : UInt64) (p : Fields)
    (state op condition : UInt64) (w : Fields) (episode : UInt64) (x : Slot) :
    Returned compiled.module env store site active p state op condition w episode x
      (shared site active p state op condition w episode x) := by
  have h := compiled.shared.pure env store (site, active, p, state, op, condition, w, episode, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem answers_of (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    {site active : UInt64} {p : Fields} {state op condition : UInt64} {w : Fields}
    {episode : UInt64} {x : Slot} {out : UInt64 × UInt64 × Slot}
    {P : UInt64 × UInt64 × Slot → Prop}
    (ran : Returned mod env store site active p state op condition w episode x out) (hp : P out) :
    Answers mod env store site active p state op condition w episode x P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

/-- Arbitrary words: code 16 exactly for malformed storage, with the state and
slot words returned as received, and agreement with a book that the words
represent otherwise.  For every book that the words represent: agreement with
`Authority.answer` and `Authority.advance`.  For every book that a list of
requests reaches: the ok code exactly when `Authority.Allows` holds. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ site active p state op condition w e x,
      Answers mod env store site active p state op condition w e x fun out =>
        (out.2.1 = 16 ↔ Malformed state x) ∧ (Malformed state x → out = (state, 16, x)) ∧
        (¬ Malformed state x → ∃ (c : Authority.Setup UInt64) (s : Authority.Book UInt64),
          Represented c s ⟨e, decode op condition w⟩ site active p state x ∧
          Agrees c s ⟨e, decode op condition w⟩ out)) ∧
    (∀ (c : Authority.Setup UInt64) (s : Authority.Book UInt64)
        site active p state op condition w e x,
      Represented c s ⟨e, decode op condition w⟩ site active p state x →
      Answers mod env store site active p state op condition w e x
        (Agrees c s ⟨e, decode op condition w⟩)) ∧
    (∀ (c : Authority.Setup UInt64) (qs : List (Authority.Request UInt64))
        site active p state op condition w e x,
      Represented c (Authority.execute c qs) ⟨e, decode op condition w⟩ site active p state x →
      Answers mod env store site active p state op condition w e x fun out =>
        Agrees c (Authority.execute c qs) ⟨e, decode op condition w⟩ out ∧
        (out.2.1 = answerCode (decode op condition w) .ok ↔
          Authority.Allows c (Authority.ledger c qs) ⟨e, decode op condition w⟩))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun site active p state op condition w e x => ?_,
    fun c s site active p state op condition w e x rep => ?_,
    fun c qs site active p state op condition w e x rep => ?_⟩
  · refine answers_of _ env store (call env store site active p state op condition w e x)
      ⟨(shared_storage site active p state op condition w e x).1,
        (shared_storage site active p state op condition w e x).2, fun good => ?_⟩
    obtain ⟨c, s, rep⟩ := represented_exists site active p state op condition w e x good
    exact ⟨c, s, rep, shared_agrees c s e site active state op condition p w x rep⟩
  · exact answers_of _ env store (call env store site active p state op condition w e x)
      (shared_agrees c s e site active state op condition p w x rep)
  · exact answers_of _ env store (call env store site active p state op condition w e x)
      ⟨shared_agrees c _ e site active state op condition p w x rep,
        shared_allows c qs e site active state op condition p w x rep⟩

/-- Each call reads the tables left by the preceding calls, including calls
from other episodes.  The final tables account for every outstanding grant. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (c : Authority.Setup UInt64) :
    Storage → List (Authority.Request UInt64) → List Invocation → Prop
  | m, qs, [] => m.AccountsFor c qs
  | m, qs, i :: is =>
    ∃ out, Returned mod env store i.site i.active i.plan (m.state i.episode)
        i.message.op i.message.condition i.message.fields i.episode (m.slot i.strip) out ∧
      Agrees c (Authority.execute c qs) i.request out ∧
      (out.2.1 = answerCode i.request.message .ok ↔
        Authority.Allows c (Authority.ledger c qs) i.request) ∧
      Calls mod env store c (m.save i out) (qs ++ [i.request]) is

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (c : Authority.Setup UInt64)
    (m : Storage) (qs : List (Authority.Request UInt64)) (xs : List Invocation)
    (rep : m.Represents (Authority.execute c qs)) (bound : ∀ i ∈ xs, i.Bound c) :
    Calls compiled.module env store c m qs xs := by
  induction xs generalizing m qs with
  | nil => exact rep.accountsFor
  | cons i rest ih =>
    have table := bound i (.head _)
    have input := rep.load table
    have ok := shared_agrees c _ i.episode i.site i.active _ i.message.op i.message.condition
      i.plan i.message.fields _ input
    refine ⟨_, call env store _ _ _ _ _ _ _ _ _, ok, ?_, ?_⟩
    · rw [ok.reply]
      exact (answerCode_ok c _ i.request).trans (Authority.next_iff c qs _)
    · apply ih _ _ _ (fun x mem => bound x (.tail _ mem))
      rw [Authority.execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact rep.preserve table ok

def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (c : Authority.Setup UInt64) (xs : List Invocation),
    (∀ i ∈ xs, i.Bound c) → Calls mod env store c Storage.empty [] xs

theorem series : Series compiled.module :=
  fun env store c xs => calls_from env store c Storage.empty [] xs Storage.empty_represents

/-- Any sequence of raw messages can use the same plan table. -/
theorem Series.ofTable {mod : Wasm.Module} (checked : Series mod) (env : HostEnv Unit)
    (store : Store Unit) (a : Airport) (plans : UInt64 → Fields) (small : a.name.key < 2 ^ 64)
    (xs : List (UInt64 × Stream.Message)) :
    Calls mod env store ⟨a, fun k => (plans k).plan⟩ Storage.empty []
      (xs.map fun x => Invocation.ofTable a plans x.1 x.2) := by
  apply checked
  intro i mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact Invocation.ofTable_bound a plans x.1 x.2 small

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "shared", 22),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "shared" = some 22 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 30 .i64, List.replicate 6 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store site active p state op condition w e x,
      Returned mod env store site active p state op condition w e x
        (shared site active p state op condition w e x)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call
#print axioms behavior
#print axioms interface
#print axioms series
#print axioms Series.ofTable

end Demos.ATC.Shared
