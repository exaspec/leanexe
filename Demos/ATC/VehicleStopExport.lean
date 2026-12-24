module

public import Demos.ATC.VehicleStopVerified
public import Demos.ATC.VehicleStopRefine
public import Verified.Call

@[expose] public section

/-! The export `observe` of `atcVehicleStop` as WebAssembly calls.

* `call`: every run of function 15 on any eleven words returns the three words of `observe` and
  keeps the store.
* `behavior`: on arbitrary words, both outcome words are 0 exactly for refused words, which return
  the state word unchanged, and otherwise the state word is the step's and the outcome words read
  it.  On the state word of any history's evidence about a visit with valid words, the call
  returns the state word of the history with the event, and outcome words that are the codes of
  `Requirement` and `Breach` of that history.
* `series`: from the state word 1, each call of any sequence returns the codes of `Requirement`
  and `Breach` of the history of the events so far.

The host keeps one state word for each visit, starting at 1.  For every event of the history of
all participants, in order, it calls `observe` once for each visit with that visit's words and
state word, and replaces the state word by the first result, so an event whose visit is unresolved
reaches every visit that it may concern.  The binding words of a visit name its participant, key,
airport, and strip, all nonzero, and the previous-runway word is 1 when the route crossed another
runway first and 0 otherwise.  When the host evaluates several possible histories of a visit, for
an unknown route, an unresolved order, or an incomplete record, it keeps a state word for each and
reports an outcome as unknown when they differ.  A name that the host cannot resolve or
support goes as the word 0.  Here a runway word 0 is a missing part of a runway, while the convoy
interface `atcConvoy` reads the same word as a runway, so the host sends an instruction whose runway
it could not resolve to `atcConvoy` only after resolving it.  The combined criterion of an entry
needs both modules' results on the same history.  It holds when `atcConvoy` reports an
authorization in force and the requirement word is 1, which `permitted_history` states for a
history whose events all concern the visit or cannot.  It fails when `atcConvoy` reports none or
the requirement word is 2, and it is unknown when `atcConvoy` reports an authorization and the
requirement word is 3. -/

namespace Demos.ATC.VehicleStop.Words

open Wasm LeanExe.Pipeline
open Demos.ATC.Convoy (Binding)

/-- The eleven argument words in host order. -/
def arguments (v : Visit) (m tag ep ek a s : UInt64) : List Value :=
  [v.participant, v.key, v.airport, v.strip, v.previous, m, tag, ep, ek, a, s].map Value.i64

/-- The three result words in host order: the state word and the two outcome words. -/
def results (out : UInt64 × UInt64 × UInt64) : List Value :=
  [out.1, out.2.1, out.2.2].map Value.i64

def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (v : Visit)
    (m tag ep ek a s : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 15 store (arguments v m tag ep ek a s).reverse
    fun final vs => final = store ∧ vs = (results out).reverse

/-- Every run of function 15 keeps the store and returns results that meet `P`. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (v : Visit)
    (m tag ep ek a s : UInt64) (P : UInt64 × UInt64 × UInt64 → Prop) : Prop :=
  Runs false env mod 15 store (arguments v m tag ep ek a s).reverse
    fun final vs => final = store ∧ ∃ out, vs = (results out).reverse ∧ P out

theorem call (env : HostEnv Unit) (store : Store Unit) (v : Visit) (m tag ep ek a s : UInt64) :
    Returned compiled.module env store v m tag ep ek a s
      (observe v.participant v.key v.airport v.strip v.previous m tag ep ek a s) := by
  have h := compiled.observe.pure env store
    (v.participant, v.key, v.airport, v.strip, v.previous, m, tag, ep, ek, a, s)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem answers_of {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit} {v : Visit}
    {m tag ep ek a s : UInt64} {out : UInt64 × UInt64 × UInt64}
    {P : UInt64 × UInt64 × UInt64 → Prop}
    (ran : Returned mod env store v m tag ep ek a s out) (hp : P out) :
    Answers mod env store v m tag ep ek a s P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

/-- The words that `observe` refuses: visit words that `Visit.valid` refuses, a state word 0 or
above 255, a tag outside 1 to 28, and nonzero runway words for a tag that names no runway. -/
def Refused (v : Visit) (m tag a s : UInt64) : Prop :=
  v.valid = false ∨ m = 0 ∨ m > 255 ∨ tagOk tag a s = false

theorem observe_refused (v : Visit) (m tag ep ek a s : UInt64) :
    Refused v m tag a s →
      observe v.participant v.key v.airport v.strip v.previous m tag ep ek a s = (m, 0, 0) := by
  intro r
  unfold observe
  rw [ite_eq_left]
  simp only [Visit.valid, Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    Refused] at r
  rcases r with (((((p | k) | a') | s') | pv) | z | g | t)
  · simp [p]
  · simp [k]
  · simp [a']
  · simp [s']
  · have : (1 : UInt64) < v.previous := by
      simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at pv ⊢
      omega
    simp [this]
  · simp [z]
  · simp [g]
  · simp [t]

theorem outcome_ne_zero (m has : UInt64) : outcome m has ≠ 0 := by
  unfold outcome
  repeat' split
  all_goals decide

theorem observe_valid (v : Visit) (m tag ep ek a s : UInt64) (r : ¬Refused v m tag a s) :
    observe v.participant v.key v.airport v.strip v.previous m tag ep ek a s =
      (advance (v.previous == 1) v.participant v.key v.airport v.strip m tag ep ek a s,
        requirement (advance (v.previous == 1) v.participant v.key v.airport v.strip m tag ep
          ek a s),
        breach (advance (v.previous == 1) v.participant v.key v.airport v.strip m tag ep ek a
          s)) := by
  unfold observe
  rw [ite_eq_right]
  simp only [Refused, not_or, Bool.not_eq_false] at r
  obtain ⟨vv, z, g, t⟩ := r
  simp only [Visit.valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at vv
  obtain ⟨⟨⟨⟨np, nk⟩, na⟩, ns⟩, pv⟩ := vv
  have prev : ¬(v.previous > 1) := by
    intro gt
    have : v.previous.toNat ≤ 1 := by simpa [UInt64.le_iff_toNat_le] using pv
    have : 1 < v.previous.toNat := by simpa [UInt64.lt_iff_toNat_lt] using gt
    omega
  simp [np, nk, na, ns, prev, z, g, t]

/-- A proposed entry, tag 18, leaves the state word unchanged and returns the outcome words of the
state word received. -/
theorem proposed_keeps (v : Visit) (m ep ek : UInt64) (r : ¬Refused v m 18 0 0) :
    observe v.participant v.key v.airport v.strip v.previous m 18 ep ek 0 0 =
      (m, requirement m, breach m) := by
  rw [observe_valid v m 18 ep ek 0 0 r]
  simp [advance, effect]

theorem outcome_iff (o : Outcome) (P : List Item → Prop) [DecidablePred P] (es : List Evidence)
    (w : UInt64) (hw : w = (judged P es).code) : w = o.code ↔ Judged P es o := by
  rw [hw, judged_iff]
  constructor
  · intro h
    cases e : judged P es <;> cases o <;> simp [e, Outcome.code] at h ⊢
  · intro h
    rw [h]

/-- Arbitrary words: both outcome words are 0 exactly for refused words, which return the state
word as received, and otherwise the state word is `advance`'s, with the outcome words read from
it.  For visit words that `Visit.valid` accepts, every binding with those words, and every history
`h` of all participants: on the state word of the evidence that `h` gives about the visit, the
call with the words of an event returns the state word of the evidence of `h` with the event, and
its outcome words are the codes of `Requirement` and `Breach` of that history. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ v m tag ep ek a s,
      Answers mod env store v m tag ep ek a s fun out =>
        (out.2.1 = 0 ↔ Refused v m tag a s) ∧ (out.2.2 = 0 ↔ Refused v m tag a s) ∧
        (Refused v m tag a s → out = (m, 0, 0)) ∧
        (¬Refused v m tag a s →
          out.1 = advance (v.previous == 1) v.participant v.key v.airport v.strip m tag ep ek a
            s ∧ out.2.1 = requirement out.1 ∧ out.2.2 = breach out.1)) ∧
    (∀ (v : Visit), v.valid = true → ∀ (b : Binding UInt64), v.Binds b →
      ∀ (h : List (Event UInt64)) (i : Input),
        Answers mod env store v (possible b.runway b.predecessor (evidence b h)) i.signal.tag
          i.participant i.visit i.signal.runway.1 i.signal.runway.2 fun out =>
            out.1 = possible b.runway b.predecessor (evidence b (h ++ [i.event])) ∧
            (∀ o, out.2.1 = o.code ↔ Requirement b (h ++ [i.event]) o) ∧
            (∀ o, out.2.2 = o.code ↔ Breach b (h ++ [i.event]) o))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun v m tag ep ek a s => answers_of (call env store v m tag ep ek a s) ?_,
    fun v ok b hb h i => answers_of (call env store _ _ _ _ _ _ _) ?_⟩
  · by_cases r : Refused v m tag a s
    · rw [observe_refused v m tag ep ek a s r]
      exact ⟨iff_of_true rfl r, iff_of_true rfl r, fun _ => rfl, fun n => absurd r n⟩
    · rw [observe_valid v m tag ep ek a s r]
      exact ⟨iff_of_false (outcome_ne_zero _ _) r, iff_of_false (outcome_ne_zero _ _) r,
        fun n => absurd n r, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [observe_input v ok hb h i]
    exact ⟨rfl, fun o => outcome_iff o _ _ _ rfl, fun o => outcome_iff o _ _ _ rfl⟩

/-- From the state word 1, the call for any event after any earlier events, on the state word that
the calls for those events returned, returns the state word of all of them and the codes of
`Requirement` and `Breach` of the history of their events, for every binding with the visit's
words. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (v : Visit), v.valid = true →
    ∀ (b : Binding UInt64), v.Binds b → ∀ (pre : List Input) (i : Input),
      Answers mod env store v (run v pre) i.signal.tag i.participant i.visit i.signal.runway.1
        i.signal.runway.2 fun out =>
          out.1 = run v (pre ++ [i]) ∧
          (∀ o, out.2.1 = o.code ↔ Requirement b ((pre ++ [i]).map Input.event) o) ∧
          (∀ o, out.2.2 = o.code ↔ Breach b ((pre ++ [i]).map Input.event) o)

theorem series : Series compiled.module := by
  intro env store v ok b hb pre i
  refine answers_of (call env store _ _ _ _ _ _ _) ?_
  rw [run_possible v ok hb, observe_input v ok hb, run_possible v ok hb, List.map_append,
    List.map_cons, List.map_nil]
  exact ⟨rfl, fun o => outcome_iff o _ _ _ rfl, fun o => outcome_iff o _ _ _ rfl⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "observe", 15), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 15 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 11 .i64, List.replicate 3 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store v m tag ep ek a s,
      Returned mod env store v m tag ep ek a s
        (observe v.participant v.key v.airport v.strip v.previous m tag ep ek a s)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call
#print axioms proposed_keeps
#print axioms behavior
#print axioms series
#print axioms interface

end Demos.ATC.VehicleStop.Words
