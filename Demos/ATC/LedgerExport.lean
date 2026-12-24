module

public import Demos.ATC.LedgerVerified
public import Demos.ATC.LedgerCalls
public import Demos.ATC.LedgerCases
public import Verified.Call

@[expose] public section

/-! Calls of the compiled ledger, `atcLedger.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `observe` | 11 | flag word, observation tag | flag word, reply |
| `gather` | 7 | fold word, result code | fold word |
| `start` | 9 | complete word | complete word, duty word |
| `tally` | 10 | runway airport, runway strip, complete, duty, visit airport, visit strip, flag word | complete word, duty word |
| `propose` | 12 | visit key, held, owner key, flag word, complete, duty, fold word | held, owner key, flag word, reply |
| `reconcile` | 13 | visit key, held, owner key, flag word, fold word | held, owner key, flag word, reply |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: reply 0 exactly on malformed words, with the
state words returned as received, and otherwise the typed decision on the values that the words
encode; a granted proposal read a free owner, a fresh flag word, the complete word 1, a duty word
0, and met checks; a tally fold from `start` that ends with complete 1 and duty 0 read the
complete word 1 and no listed flag word of the runway with an open duty; and a reconciliation
changes the owner words only when they name its visit.  `Series` follows the actual calls over any
history of any length from empty tables: each call takes the words that the earlier calls stored,
and every reply is the code of the specified reply over the history before the input.
`HostSeries` does the same for the histories that the host builds with a complete enumeration of
recorded keys, where a proposal is granted exactly when the visit is fresh, the completeness claim
holds, the checks are endorsed, no visit holds the runway, and no visit of the runway has an open
duty.  A malformed call returns the words it received, so storing them changes no table
(`malformed_tables`).

The host does the following, and the theorems assume it.
* It binds every visit key once, to the airport and strip words of one physical runway, whatever
  position or designator names it, and to a kind, and it never reuses a key: a later movement of
  the same aircraft, a group formed again, or a group whose membership changes gets a new key.  A
  group is one visit only when the host establishes that its members are the same addressed
  visit; the host keeps each member's convoy record apart and resolves every member through the
  convoy monitor.
* It keeps for each runway the owner words and for each visit the flag word that the last call
  returned, starting at zero, and passes them back unchanged; it never passes words of its own
  choice for a runway's availability.  It keeps for each runway the record of every visit key it
  ever recorded there.  An owner word, flag word, or recorded key that the host loses or replaces
  voids the theorems.
* It makes the calls for every input in the order of the history, which is the order in which
  the host receives the observations.  Every observation of every visit goes through `observe`
  once, contradictory ones included.  An issue, entry, or occupancy opens or renews the visit's
  duty while the duty is open or after its reconciliation, also when its first report arrives
  after that reconciliation.  The host passes no stale copy of an observation that it already
  passed.  An observed issue, entry, or occupancy of a group member is posted as an observation
  of the key of the group visit during which it occurred.
* For each proposal it runs `start` with the completeness claim about information outside the
  record, 0 when an external inventory is absent or untrusted, and a `tally` call for every key it
  ever recorded for the runway, from its own record, together with any external keys, which can
  only add to the list; repetitions do not change the tally.
* For each proposal and reconciliation it runs `gather` for every requirement that applies to the
  visit's kind and the action, in any order, with the current result of each monitor as a code 1
  to 5, and the code 4 for a requirement whose result is missing.  The monitors of a visit restart
  their release evidence at the visit's accepted grant and at every opening of the visit; a
  refused proposal neither restarts nor ends it.  For a group, member resolution counts only after
  the latest accepted grant or opening of the group's current key.
* It treats reply 0 as a malformed call that recorded nothing, distinct from every refusal, and
  corrects and repeats the call before any later call of that visit or any proposal on that
  runway. -/

namespace Demos.ATC.Ledger.Words

open Wasm LeanExe.Pipeline Demos.ATC.Ledger

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

abbrev Four := UInt64 × UInt64 × UInt64 × UInt64

def Four.words (o : Four) : List UInt64 := [o.1, o.2.1, o.2.2.1, o.2.2.2]

def Pair.words (o : Pair) : List UInt64 := [o.1, o.2]

theorem observe_call (env : HostEnv Unit) (store : Store Unit) (slot tag : UInt64) :
    Returned compiled.module env store 11 [slot, tag] (observe slot tag |> Pair.words) := by
  have h := compiled.observe.pure env store (slot, tag)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem gather_call (env : HostEnv Unit) (store : Store Unit) (acc code : UInt64) :
    Returned compiled.module env store 7 [acc, code] [gather acc code] := by
  have h := compiled.gather.pure env store (acc, code)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem start_call (env : HostEnv Unit) (store : Store Unit) (complete : UInt64) :
    Returned compiled.module env store 9 [complete] (start complete |> Pair.words) := by
  have h := compiled.start.pure env store complete
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem tally_call (env : HostEnv Unit) (store : Store Unit) (ra rs c d va vs s : UInt64) :
    Returned compiled.module env store 10 [ra, rs, c, d, va, vs, s]
      (tally ra rs c d va vs s |> Pair.words) := by
  have h := compiled.tally.pure env store (ra, rs, c, d, va, vs, s)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem propose_call (env : HostEnv Unit) (store : Store Unit)
    (k held owner slot c d acc : UInt64) :
    Returned compiled.module env store 12 [k, held, owner, slot, c, d, acc]
      (propose k held owner slot c d acc |> Four.words) := by
  have h := compiled.propose.pure env store (k, held, owner, slot, c, d, acc)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem reconcile_call (env : HostEnv Unit) (store : Store Unit) (k held owner slot acc : UInt64) :
    Returned compiled.module env store 13 [k, held, owner, slot, acc]
      (reconcile k held owner slot acc |> Four.words) := by
  have h := compiled.reconcile.pure env store (k, held, owner, slot, acc)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "gather", 7), (0, "start", 9), (0, "tally", 10),
    (0, "observe", 11), (0, "propose", 12), (0, "reconcile", 13), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 11 ∧ mod.findExport "gather" = some 7 ∧
    mod.findExport "start" = some 9 ∧ mod.findExport "tally" = some 10 ∧
    mod.findExport "propose" = some 12 ∧ mod.findExport "reconcile" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 2 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 1 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 7 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 7 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 4 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store,
      (∀ slot tag, Returned mod env store 11 [slot, tag] (observe slot tag |> Pair.words)) ∧
      (∀ acc code, Returned mod env store 7 [acc, code] [gather acc code]) ∧
      (∀ complete, Returned mod env store 9 [complete] (start complete |> Pair.words)) ∧
      (∀ ra rs c d va vs s, Returned mod env store 10 [ra, rs, c, d, va, vs, s]
        (tally ra rs c d va vs s |> Pair.words)) ∧
      (∀ k held owner slot c d acc, Returned mod env store 12 [k, held, owner, slot, c, d, acc]
        (propose k held owner slot c d acc |> Four.words)) ∧
      (∀ k held owner slot acc, Returned mod env store 13 [k, held, owner, slot, acc]
        (reconcile k held owner slot acc |> Four.words))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, fun env store =>
      ⟨observe_call env store, gather_call env store, start_call env store, tally_call env store,
        propose_call env store, reconcile_call env store⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Every input word -/

def ObserveMalformed (slot tag : UInt64) : Prop := slotOk slot = false ∨ tag = 0 ∨ tag > 10

/-- Reply 0 exactly for a malformed flag word or tag, with the flag word returned; otherwise the
flag word of the typed observation on the slot and observation that the words encode. -/
def ObserveAnswer (slot tag : UInt64) (out : Pair) : Prop :=
  (out.2 = 0 ↔ ObserveMalformed slot tag) ∧ (ObserveMalformed slot tag → out = (slot, 0)) ∧
  (¬ ObserveMalformed slot tag → ∃ (s : Slot) (o : Observation), s.Reach ∧ s.word = slot ∧
    o.tag = tag ∧ out = ((observeSlot s o).word, 1))

theorem observe_answer (slot tag : UInt64) : ObserveAnswer slot tag (observe slot tag) := by
  by_cases bad : ObserveMalformed slot tag
  · have eq : observe slot tag = (slot, 0) := by
      unfold observe
      rw [ite_eq_left (by rcases bad with b | b | b <;> simp [b])]
    rw [eq]
    exact ⟨⟨fun _ => bad, fun _ => rfl⟩, fun _ => rfl, fun nb => absurd bad nb⟩
  · simp only [ObserveMalformed, not_or, Bool.not_eq_false] at bad
    obtain ⟨hs, h0, h10⟩ := bad
    obtain ⟨s, r, rfl⟩ := slot_of_ok hs
    obtain ⟨o, rfl⟩ := tag_of_ok h0 h10
    rw [observe_word r o]
    have nb : ¬ ObserveMalformed s.word o.tag := by
      simp only [ObserveMalformed, not_or, Bool.not_eq_false]
      exact ⟨hs, h0, h10⟩
    exact ⟨⟨fun z => by simp at z, fun b => absurd b nb⟩, fun b => absurd b nb,
      fun _ => ⟨s, o, r, rfl, rfl, rfl⟩⟩

/-- A fold word above 5 or a code outside 1 to 5 gives 6; otherwise the words encode a fold and a
result, and the call gives the typed fold. -/
def GatherAnswer (acc code out : UInt64) : Prop :=
  ((acc > 5 ∨ codeOk code = false) → out = 6) ∧
  (¬ (acc > 5 ∨ codeOk code = false) → ∃ (a : Option Result) (c : Result), accWord a = acc ∧
    c.code = code ∧ out = accWord (Ledger.gather a c))

theorem gather_answer (acc code : UInt64) : GatherAnswer acc code (gather acc code) := by
  refine ⟨fun bad => ?_, fun good => ?_⟩
  · unfold gather
    rw [ite_eq_left (by rcases bad with b | b <;> simp [b])]
  · simp only [not_or, Bool.not_eq_false] at good
    obtain ⟨a, rfl⟩ := acc_of_le good.1
    obtain ⟨c, rfl⟩ := code_of_ok good.2
    exact ⟨a, c, rfl, rfl, gather_word a c⟩

/-- Malformed tally words give the duty word 2, which every later tally call keeps; otherwise the
typed tally on the values that the words encode. -/
def TallyAnswer (ra rs c d va vs s : UInt64) (out : Pair) : Prop :=
  ((c > 1 ∨ d > 1 ∨ slotOk s = false) → out = (c, 2)) ∧
  (¬ (c > 1 ∨ d > 1 ∨ slotOk s = false) → ∃ (t : Tally) (sl : Slot), sl.Reach ∧
    bit t.complete = c ∧ bit t.duty = d ∧ sl.word = s ∧
    out = (bit (t.add (ra, rs) (va, vs) sl).complete, bit (t.add (ra, rs) (va, vs) sl).duty))

theorem tally_answer (ra rs c d va vs s : UInt64) :
    TallyAnswer ra rs c d va vs s (tally ra rs c d va vs s) := by
  refine ⟨fun bad => ?_, fun good => ?_⟩
  · unfold tally
    rw [ite_eq_left (by rcases bad with b | b | b <;> simp [b])]
  · simp only [not_or, Bool.not_eq_false] at good
    obtain ⟨hc, hd, hs⟩ := good
    obtain ⟨cb, rfl⟩ := bit_of_le hc
    obtain ⟨db, rfl⟩ := bit_of_le hd
    obtain ⟨sl, r, rfl⟩ := slot_of_ok hs
    exact ⟨⟨cb, db⟩, sl, r, rfl, rfl, rfl, tally_word ra rs va vs ⟨cb, db⟩ r⟩

/-- Reply 0 exactly on malformed words, with the state words returned; otherwise the typed
decision on the values that the words encode; and a grant only from a free owner, a fresh flag
word, the complete word 1, a duty word 0, and met checks. -/
def ProposeAnswer (k held owner slot c d acc : UInt64) (out : Four) : Prop :=
  (out.2.2.2 = 0 ↔ ProposeMalformed held owner slot c d acc) ∧
  (ProposeMalformed held owner slot c d acc → out = (held, owner, slot, 0)) ∧
  (¬ ProposeMalformed held owner slot c d acc →
    ∃ (o : Option UInt64) (s : Slot) (t : Tally) (a : Option Result), s.Reach ∧
      ownerWords o = (held, owner) ∧ s.word = slot ∧ bit t.complete = c ∧ bit t.duty = d ∧
      accWord a = acc ∧
      out = if grantReply o s t (a.getD .unknown) = .granted then
          ((ownerWords (some k)).1, (ownerWords (some k)).2, (grantSlot s).word,
            Reply.granted.code)
        else ((ownerWords o).1, (ownerWords o).2, s.word,
          (grantReply o s t (a.getD .unknown)).code)) ∧
  (out.2.2.2 = 2 → held = 0 ∧ owner = 0 ∧ slot = 0 ∧ c = 1 ∧ d = 0 ∧ worstOf acc = 1)

theorem propose_answer (k held owner slot c d acc : UInt64) :
    ProposeAnswer k held owner slot c d acc (propose k held owner slot c d acc) := by
  refine ⟨⟨fun z => ?_, fun bad => by rw [propose_malformed k bad]⟩, propose_malformed k,
    propose_valid k, propose_granted⟩
  apply Classical.byContradiction
  intro good
  obtain ⟨o, s, t, a, -, -, -, -, -, -, w⟩ := propose_valid k good
  rw [w] at z
  split at z
  · simp [Reply.code] at z
  · exact code_ne_zero _ z

def ReconcileAnswer (k held owner slot acc : UInt64) (out : Four) : Prop :=
  (out.2.2.2 = 0 ↔ ReconcileMalformed held owner slot acc) ∧
  (ReconcileMalformed held owner slot acc → out = (held, owner, slot, 0)) ∧
  (¬ ReconcileMalformed held owner slot acc →
    ∃ (o : Option UInt64) (s : Slot) (a : Option Result), s.Reach ∧
      ownerWords o = (held, owner) ∧ s.word = slot ∧ accWord a = acc ∧
      out = if releaseReply o k s (a.getD .unknown) = .reconciled then
          ((ownerWords (releaseOwner o k)).1, (ownerWords (releaseOwner o k)).2,
            (releaseSlot s).word, Reply.reconciled.code)
        else ((ownerWords o).1, (ownerWords o).2, s.word,
          (releaseReply o k s (a.getD .unknown)).code)) ∧
  ((out.1, out.2.1) ≠ (held, owner) → held = 1 ∧ owner = k)

theorem reconcile_answer (k held owner slot acc : UInt64) :
    ReconcileAnswer k held owner slot acc (reconcile k held owner slot acc) := by
  refine ⟨⟨fun z => ?_, fun bad => by rw [reconcile_malformed k bad]⟩, reconcile_malformed k,
    reconcile_valid k, reconcile_owner_words⟩
  apply Classical.byContradiction
  intro good
  obtain ⟨o, s, a, -, -, -, -, w⟩ := reconcile_valid k good
  rw [w] at z
  split at z
  · simp [Reply.code] at z
  · exact code_ne_zero _ z

/-- The `tally` calls of a list of listed words from the tally words `t`, ending with `out`. -/
def TallyCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (ra rs : UInt64) :
    Pair → List (Pair × UInt64) → Pair → Prop
  | t, [], out => out = t
  | t, v :: vs, out =>
    Returned mod env store 10 [ra, rs, t.1, t.2, v.1.1, v.1.2, v.2]
      (tally ra rs t.1 t.2 v.1.1 v.1.2 v.2 |> Pair.words) ∧
    TallyCalls mod env store ra rs (tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) vs out

theorem put_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) : put f a (f a) = f :=
  funext fun x => by unfold put; split <;> simp_all

/-- A malformed call returns the words it received, so a host that stores them keeps every table
as it was. -/
theorem malformed_tables (m : Storage) (r : Pair) (k tag held owner c d acc : UInt64)
    (ho : m.owner r = (held, owner)) :
    (ObserveMalformed (m.slot k) tag →
      (⟨m.owner, put m.slot k (observe (m.slot k) tag).1⟩ : Storage) = m) ∧
    (ProposeMalformed held owner (m.slot k) c d acc →
      (⟨put m.owner r ((propose k held owner (m.slot k) c d acc).1,
          (propose k held owner (m.slot k) c d acc).2.1),
        put m.slot k (propose k held owner (m.slot k) c d acc).2.2.1⟩ : Storage) = m) ∧
    (ReconcileMalformed held owner (m.slot k) acc →
      (⟨put m.owner r ((reconcile k held owner (m.slot k) acc).1,
          (reconcile k held owner (m.slot k) acc).2.1),
        put m.slot k (reconcile k held owner (m.slot k) acc).2.2.1⟩ : Storage) = m) := by
  refine ⟨fun bad => ?_, fun bad => ?_, fun bad => ?_⟩
  · rw [((observe_answer _ _).2.1 bad), put_self]
  · rw [propose_malformed k bad]
    simp only
    rw [← ho, put_self, put_self]
  · rw [reconcile_malformed k bad]
    simp only
    rw [← ho, put_self, put_self]

/-- The `gather` calls of a list of codes from the fold word `acc`, ending with `out`. -/
def GatherCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    UInt64 → List UInt64 → UInt64 → Prop
  | acc, [], out => out = acc
  | acc, c :: cs, out =>
    Returned mod env store 7 [acc, c] [gather acc c] ∧
    GatherCalls mod env store (gather acc c) cs out

theorem tally_calls (env : HostEnv Unit) (store : Store Unit) (ra rs : UInt64) (t : Pair)
    (vs : List (Pair × UInt64)) :
    TallyCalls compiled.module env store ra rs t vs
      (vs.foldl (fun t v => tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) t) := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih => exact ⟨tally_call env store _ _ _ _ _ _ _, ih _⟩

theorem gather_calls (env : HostEnv Unit) (store : Store Unit) (acc : UInt64) (cs : List UInt64) :
    GatherCalls compiled.module env store acc cs (cs.foldl gather acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih => exact ⟨gather_call env store _ _, ih _⟩

/-- Every call on arbitrary words keeps the store and returns the answers above.  A tally fold
from `start` over arbitrary listed words that ends with the complete word 1 and the duty word 0
read the complete word 1 and no listed flag word of the runway with an open duty.  A check fold
from 0 over arbitrary codes ends with the met result exactly when it read at least one code and
every code was 1. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ slot tag, ∃ out, Returned mod env store 11 [slot, tag] (Pair.words out) ∧
      ObserveAnswer slot tag out) ∧
    (∀ acc code, ∃ out, Returned mod env store 7 [acc, code] [out] ∧ GatherAnswer acc code out) ∧
    (∀ complete, Returned mod env store 9 [complete] [complete, 0]) ∧
    (∀ ra rs c d va vs s, ∃ out, Returned mod env store 10 [ra, rs, c, d, va, vs, s]
      (Pair.words out) ∧ TallyAnswer ra rs c d va vs s out) ∧
    (∀ k held owner slot c d acc, ∃ out, Returned mod env store 12
      [k, held, owner, slot, c, d, acc] (Four.words out) ∧
      ProposeAnswer k held owner slot c d acc out) ∧
    (∀ k held owner slot acc, ∃ out, Returned mod env store 13 [k, held, owner, slot, acc]
      (Four.words out) ∧ ReconcileAnswer k held owner slot acc out) ∧
    (∀ ra rs complete (listed : List (Pair × UInt64)) out,
      TallyCalls mod env store ra rs (start complete) listed out → out = (1, 0) →
      complete = 1 ∧ ∀ v ∈ listed, slotOk v.2 = true ∧ (v.1 = (ra, rs) → v.2 ≠ 3)) ∧
    (∀ (codes : List UInt64) out, GatherCalls mod env store 0 codes out →
      (worstOf out = 1 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 1))

theorem tallyCalls_eq {env : HostEnv Unit} {store : Store Unit} {ra rs : UInt64} {t : Pair}
    {vs : List (Pair × UInt64)} {out : Pair}
    (calls : TallyCalls compiled.module env store ra rs t vs out) :
    out = vs.foldl (fun t v => tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) t := by
  induction vs generalizing t with
  | nil => exact calls
  | cons v vs ih => exact ih calls.2

theorem gatherCalls_eq {env : HostEnv Unit} {store : Store Unit} {acc : UInt64}
    {codes : List UInt64} {out : UInt64}
    (calls : GatherCalls compiled.module env store acc codes out) :
    out = codes.foldl gather acc := by
  induction codes generalizing acc with
  | nil => exact calls
  | cons c cs ih => exact ih calls.2

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun slot tag => ⟨_, observe_call env store slot tag, observe_answer slot tag⟩,
    fun acc code => ⟨_, gather_call env store acc code, gather_answer acc code⟩,
    fun complete => start_call env store complete,
    fun ra rs c d va vs s => ⟨_, tally_call env store ra rs c d va vs s,
      tally_answer ra rs c d va vs s⟩,
    fun k held owner slot c d acc => ⟨_, propose_call env store k held owner slot c d acc,
      propose_answer k held owner slot c d acc⟩,
    fun k held owner slot acc => ⟨_, reconcile_call env store k held owner slot acc,
      reconcile_answer k held owner slot acc⟩,
    fun ra rs complete listed out calls ends => ?_, fun codes out calls => ?_⟩
  · rw [tallyCalls_eq calls] at ends
    exact roster_clear ra rs complete listed ends
  · rw [gatherCalls_eq calls]
    exact fold_met codes

/-! ## Real calls over histories -/

/-- The calls that the host makes for one input on the tables `m`. -/
def InputCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (bind : UInt64 → Visit Pair) (m : Storage) : Input Pair UInt64 → Prop
  | .observe k o =>
    Returned mod env store 11 [m.slot k, o.tag] (observe (m.slot k) o.tag |> Pair.words)
  | .notice .. => True
  | .propose k roster complete cs =>
    Returned mod env store 9 [bit complete] (start (bit complete) |> Pair.words) ∧
    TallyCalls mod env store (bind k).runway.1 (bind k).runway.2 (start (bit complete))
      (roster.map fun j => ((bind j).runway, m.slot j))
      (rosterWords bind m (bind k).runway roster complete) ∧
    GatherCalls mod env store 0 (cs.map Result.code) (checksWord cs) ∧
    Returned mod env store 12
      [k, (m.owner (bind k).runway).1, (m.owner (bind k).runway).2, m.slot k,
        (rosterWords bind m (bind k).runway roster complete).1,
        (rosterWords bind m (bind k).runway roster complete).2, checksWord cs]
      (propose k (m.owner (bind k).runway).1 (m.owner (bind k).runway).2 (m.slot k)
        (rosterWords bind m (bind k).runway roster complete).1
        (rosterWords bind m (bind k).runway roster complete).2 (checksWord cs) |> Four.words)
  | .reconcile k cs =>
    GatherCalls mod env store 0 (cs.map Result.code) (checksWord cs) ∧
    Returned mod env store 13
      [k, (m.owner (bind k).runway).1, (m.owner (bind k).runway).2, m.slot k, checksWord cs]
      (reconcile k (m.owner (bind k).runway).1 (m.owner (bind k).runway).2 (m.slot k)
        (checksWord cs) |> Four.words)

/-- The calls for the inputs `rest` from the tables `m` after the inputs `past`: each input's calls
read the tables that the earlier calls left, its reply is the code of the specified reply after
`past`, and the tables after the last input encode the typed state. -/
def Steps (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (bind : UInt64 → Visit Pair) : Storage → List (Input Pair UInt64) → List (Input Pair UInt64) →
      Prop
  | m, past, [] => m.Represents (run bind past)
  | m, past, x :: rest =>
    InputCalls mod env store bind m x ∧
    (m.call bind x).2 = (specReply bind (labels bind past) x).code ∧
    Steps mod env store bind (m.call bind x).1 (past ++ [x]) rest

theorem input_calls (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (m : Storage) (x : Input Pair UInt64) : InputCalls compiled.module env store bind m x := by
  cases x with
  | observe k o => exact observe_call env store _ _
  | notice r n => trivial
  | propose k roster complete cs =>
    refine ⟨start_call env store _, ?_, ?_, propose_call env store _ _ _ _ _ _ _⟩
    · have := tally_calls env store (bind k).runway.1 (bind k).runway.2 (start (bit complete))
        (roster.map fun j => ((bind j).runway, m.slot j))
      rw [List.foldl_map] at this
      exact this
    · have := gather_calls env store 0 (cs.map Result.code)
      rw [List.foldl_map] at this
      exact this
  | reconcile k cs =>
    refine ⟨?_, reconcile_call env store _ _ _ _ _⟩
    have := gather_calls env store 0 (cs.map Result.code)
    rw [List.foldl_map] at this
    exact this

theorem steps_from (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (m : Storage) (past rest : List (Input Pair UInt64)) (rep : m.Represents (run bind past)) :
    Steps compiled.module env store bind m past rest := by
  induction rest generalizing m past with
  | nil => exact rep
  | cons x rest ih =>
    obtain ⟨reply, rep'⟩ := call_step (bind := bind) rep x
    refine ⟨input_calls env store bind m x, ?_, ?_⟩
    · rw [reply, step_reply (run_represents bind past) x]
    · apply ih
      rw [run_snoc]
      exact rep'

/-- Real calls over every history, of any length, from empty tables. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (h : List (Input Pair UInt64)), Steps mod env store bind Storage.empty [] h

theorem series : Series compiled.module :=
  fun env store bind h => steps_from env store bind Storage.empty [] h Storage.empty_represents

/-- Real calls over every history that the host builds with a complete enumeration of recorded
keys: the calls follow `Steps`, and every proposal's reply is the grant code exactly when the
visit is fresh, the completeness claim holds, the checks are endorsed, no visit holds the
runway, and no visit of the runway has an open duty. -/
def HostSeries (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (e : Enumeration Pair UInt64), e.Complete bind → ∀ rs : List (Request Pair UInt64),
    Steps mod env store bind Storage.empty [] (build bind e rs) ∧
    ∀ k ext complete cs,
      ((Storage.run bind (build bind e rs)).call bind
          ((Request.propose k ext complete cs).input bind e (build bind e rs))).2 = 2 ↔
        ¬ Used (labels bind (build bind e rs)) k ∧ complete = true ∧ Endorsed cs ∧
          ¬ Active bind (labels bind (build bind e rs)) (bind k).runway ∧
          ∀ j, (bind j).runway = (bind k).runway → ¬ Open (labels bind (build bind e rs)) j

theorem hostSeries : HostSeries compiled.module := by
  intro env store bind e ce rs
  refine ⟨series env store bind _, fun k ext complete cs => ?_⟩
  rw [(call_step (storage_run bind _) _).1, step_reply (run_represents bind _),
    ← build_grant_iff bind ce _ k ext complete cs]
  exact ⟨fun g => code_inj (b := Reply.granted) g, fun g => by rw [g]; rfl⟩

/-! ## Examples over real calls -/

def runwayA : Pair := (1, 4)
def runwayB : Pair := (1, 13)

/-- Runway C has the strip word of A at another airport. -/
def runwayC : Pair := (2, 4)

/-- 21 an arrival, 22 a departure, 23 a tug, 24 a group crossing, and 25 a vehicle on A, 31 a
departure on B, and 41 a vehicle on C. -/
def bindE : UInt64 → Visit Pair := fun k =>
  if k == 21 then ⟨runwayA, .arrival⟩ else if k == 22 then ⟨runwayA, .departure⟩
  else if k == 23 then ⟨runwayA, .tug⟩ else if k == 24 then ⟨runwayA, .crossing⟩
  else if k == 25 then ⟨runwayA, .vehicle⟩ else if k == 31 then ⟨runwayB, .departure⟩
  else if k == 41 then ⟨runwayC, .vehicle⟩ else ⟨(0, 0), .vehicle⟩

def rosterE : List UInt64 := [21, 22, 23, 24]

/-- A grant of A to the arrival; a refused grant to the departure, followed by an observed issue
to it anyway; a grant of B; a failed release of the arrival with a pending requirement, then a
valid one; the departure's duty blocks the tug until reconciled; the group's check codes, which
stand for the convoy monitor's results, grant it, refuse its release while a member is
unresolved, and release it; a stale release of the arrival and a repeated release of the
departure answer unmatched; and the departure, used by its observation, cannot be granted. -/
def historyE : List (Input Pair UInt64) :=
  [.propose 21 rosterE true [.met, .met], .propose 22 rosterE true [.met],
    .observe 22 .issued, .propose 31 [31] true [.met], .observe 21 .occupied,
    .reconcile 21 [.met, .pending], .reconcile 21 [.met, .met], .propose 23 rosterE true [.met],
    .reconcile 22 [.met], .propose 24 rosterE true [.met], .observe 24 .entered,
    .reconcile 24 [.pending], .reconcile 24 [.met], .reconcile 21 [.met],
    .propose 23 rosterE true [.met], .reconcile 22 [.met], .propose 22 rosterE true [.met]]

def codesE : List UInt64 := [2, 6, 1, 2, 1, 13, 3, 7, 3, 2, 1, 13, 3, 8, 2, 8, 4]

theorem example_replies :
    (specReplies bindE historyE).map Reply.code = codesE ∧
      Storage.replies bindE historyE = codesE := by
  refine ⟨by decide +kernel, ?_⟩
  rw [storage_replies]
  decide +kernel

/-- The actual calls of `historyE` follow `Steps` from empty tables, with the replies of
`codesE`. -/
theorem example_series (env : HostEnv Unit) (store : Store Unit) :
    Steps compiled.module env store bindE Storage.empty [] historyE ∧
      Storage.replies bindE historyE = codesE :=
  ⟨series env store bindE historyE, example_replies.2⟩

/-- Requests of a host that builds every roster from the keys it recorded for the runway, by any of
the three complete enumerations.  B is granted and instructed, and a vehicle enters C, whose strip
word is A's.  A vehicle intrudes on A, and after a closure of A and a clear observation its duty
still refuses the arrival, whose external list names the visits on B and C.  Releases of the
intrusion with no check, an inconsistent check, and failed and pending checks are refused, and an
endorsed one succeeds.  An incomplete external inventory refuses the arrival; then it is granted,
the open duties on B and C not counting for A.  A departure's intrusion is reconciled and leaves
the arrival's grant.  The tug, observed clear, stopped short, cancelled, reported, called by
transmission and emergency, and handed off, is still fresh and is refused because the arrival
holds A.  A proposal with no check is refused as unknown. -/
def requestsF : List (Request Pair UInt64) :=
  [.propose 31 [] true [.met], .observe 31 .issued, .observe 41 .entered, .observe 25 .entered,
    .notice runwayA .closure, .observe 25 .clear, .propose 21 [31, 41] true [.met],
    .reconcile 25 [], .reconcile 25 [.met, .inconsistent], .reconcile 25 [.failed, .pending],
    .reconcile 25 [.met], .propose 21 [31, 41] false [.met], .propose 21 [31, 41] true [.met],
    .observe 22 .entered, .reconcile 22 [.met], .observe 23 .clear, .observe 23 .stopShort,
    .observe 23 .cancel, .observe 23 .report, .observe 23 .transmission, .observe 23 .emergency,
    .observe 23 .handoff, .propose 23 [] true [.met], .observe 21 .report, .propose 24 [] true []]

def codesF : List UInt64 :=
  [2, 1, 1, 1, 1, 1, 7, 14, 15, 12, 3, 5, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 6, 1, 14]

theorem host_example :
    (specReplies bindE (build bindE (recorded bindE) requestsF)).map Reply.code = codesF ∧
      Storage.replies bindE (build bindE (recorded bindE) requestsF) = codesF ∧
      Storage.replies bindE (build bindE (distinct bindE) requestsF) = codesF ∧
      Storage.replies bindE (build bindE allKeys requestsF) = codesF := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  all_goals rw [storage_replies]; decide +kernel

/-- The group stream of `Demos.ATC.Ledger.Cases`, whose requirements come from the convoy
monitor, as words: runway A of the cases is the pair (1, 4). -/
def caseWords (x : Input Runway Nat) : Input Pair UInt64 :=
  match x with
  | .observe k o => .observe k.toUInt64 o
  | .propose k roster complete cs => .propose k.toUInt64 (roster.map Nat.toUInt64) complete cs
  | .reconcile k cs => .reconcile k.toUInt64 cs
  | .notice r n => .notice (r.airport.key.toUInt64, r.strip.key.toUInt64) n

def bindG : UInt64 → Visit Pair := fun k =>
  let v := Cases.bindG k.toNat
  ⟨(v.runway.airport.key.toUInt64, v.runway.strip.key.toUInt64), v.kind⟩

def groupWords : List (Input Pair UInt64) :=
  (Cases.groupHost.inputs Cases.groupStream).map caseWords

theorem group_replies :
    (specReplies bindG groupWords).map Reply.code = [2, 1, 1, 13, 3] ∧
      Storage.replies bindG groupWords = [2, 1, 1, 13, 3] := by
  refine ⟨by decide +kernel, ?_⟩
  rw [storage_replies]
  decide +kernel

#print axioms observe_call
#print axioms gather_call
#print axioms start_call
#print axioms tally_call
#print axioms propose_call
#print axioms reconcile_call
#print axioms interface
#print axioms observe_answer
#print axioms gather_answer
#print axioms tally_answer
#print axioms propose_answer
#print axioms reconcile_answer
#print axioms behavior
#print axioms series
#print axioms hostSeries
#print axioms example_replies
#print axioms example_series
#print axioms group_replies
#print axioms host_example
#print axioms malformed_tables

end Demos.ATC.Ledger.Words
