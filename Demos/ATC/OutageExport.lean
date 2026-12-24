module

public import Demos.ATC.OutageVerified
public import Demos.ATC.OutageProof
public import Demos.ATC.RescueExport
public import Verified.Call

@[expose] public section

/-! Calls of the compiled outage evidence checks, `atcOutage.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `outage` | 13 | change key, last, facts, duties, event key, tag, x, y, z, time | last, facts, duties, carriers, content, closure, inspector, operations, available, closed |
| `permit` | 14 | coverage, available | outcome |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: the refused words, that a refused call returns
the state words as received with findings 0, and that an accepted call returns state words that
the export accepts again and nonzero findings.  `Series` follows real calls over any stream: each
call takes the words that the previous call returned, and its findings are the codes of the
specification's findings of the change's record so far.  `Joint` composes the real call of
`capability` of `atcRescue` for a proposed operation with the real calls of `permit` over every
change of the stream.

The host keeps three state words for each change, starting at three zeros, under the change's
positive key.  It calls `outage` for every event of the stream, in order, on the words of each
change whose findings it needs, with the event's own key, so the events of other changes leave
them.  For a proposed air carrier operation it folds `permit` over the `available` findings of
the keys of every change of the stream, from 1, calls `capability` of `atcRescue` with the
operation's item on the conditions word, and calls `permit` with that reply and the folded word.
The theorems cover the calls and the specification's findings.  The host's evidence, attribution,
keys, order, and times lie outside them, as the documentation of `Demos.ATC.Outage` lists, and so
does its passing the words that the previous call returned: `Behavior` gives the result for any
words in range, and `Series` the results over a stream from three zeros. -/

namespace Demos.ATC.Outage.Words

open Wasm LeanExe.Pipeline Demos.ATC.Outage
open Demos.ATC.Rescue (Outcome Outcome.code)

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

/-- Every run of entry `entry` keeps the store and returns the words of a value that meets `P`. -/
def Answers {α : Type} (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (entry : Nat) (args : List UInt64) (words : α → List UInt64) (P : α → Prop) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ out, vs = ((words out).map Value.i64).reverse ∧ P out

theorem answers_of {α : Type} {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit}
    {entry : Nat} {args : List UInt64} {words : α → List UInt64} {out : α} {P : α → Prop}
    (ran : Returned mod env store entry args (words out)) (hp : P out) :
    Answers mod env store entry args words P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

def Ten.words (o : Ten) : List UInt64 :=
  [o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1,
    o.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.2]

def One.words (o : UInt64) : List UInt64 := [o]

theorem outage_call (env : HostEnv Unit) (store : Store Unit)
    (k last facts duties key tag x y z t : UInt64) :
    Returned compiled.module env store 13 [k, last, facts, duties, key, tag, x, y, z, t]
      (Ten.words (outage k last facts duties key tag x y z t)) := by
  have h := compiled.outage.pure env store (k, last, facts, duties, key, tag, x, y, z, t)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem permit_call (env : HostEnv Unit) (store : Store Unit) (c a : UInt64) :
    Returned compiled.module env store 14 [c, a] (One.words (permit c a)) := by
  have h := compiled.permit.pure env store (c, a)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! ## Arbitrary words -/

/-- The words that `outage` refuses: a change key or event key 0, state words that `stateOk`
refuses, and act words that `actOk` refuses. -/
def OutageRefused (k key facts duties tag x y z : UInt64) : Prop :=
  k = 0 ∨ key = 0 ∨ stateOk facts duties = false ∨ actOk tag x y z = false

theorem fits_unpack {last facts duties : UInt64} (ok : stateOk facts duties = true) :
    Fits (unpack last facts duties) := by
  simp only [stateOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.2, ok.1.2⟩

theorem act_bounds {tag x y z : UInt64} (h : actOk tag x y z = true) : x ≤ 2 ∧ y ≤ 2 := by
  unfold actOk at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, by rw [h.1.2]; decide⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨by rw [h.1.1.2]; decide, by rw [h.1.2]; decide⟩

theorem duty_ne (a : UInt64) (d m p : Bool) : duty a d m p ≠ 0 := by
  unfold duty
  repeat' split
  all_goals decide

theorem findings_ne (s : State) :
    (findings s).1 ≠ 0 ∧ (findings s).2.1 ≠ 0 ∧ (findings s).2.2.1 ≠ 0 ∧
      (findings s).2.2.2.1 ≠ 0 ∧ (findings s).2.2.2.2.1 ≠ 0 ∧ (findings s).2.2.2.2.2.1 ≠ 0 ∧
      (findings s).2.2.2.2.2.2 ≠ 0 := by
  unfold findings
  split
  · decide
  split
  · decide
  · dsimp only
    refine ⟨duty_ne _ _ _ _, duty_ne _ _ _ _, duty_ne _ _ _ _, duty_ne _ _ _ _, ?_, ?_, ?_⟩ <;>
      (repeat' split) <;> decide

theorem outage_words_arbitrary (k last facts duties key tag x y z t : UInt64) :
    (OutageRefused k key facts duties tag x y z →
      outage k last facts duties key tag x y z t = (last, facts, duties, 0, 0, 0, 0, 0, 0, 0)) ∧
      (¬OutageRefused k key facts duties tag x y z →
        outage k last facts duties key tag x y z t =
          results (if key = k then step (unpack last facts duties) tag x y z t
            else unpack last facts duties) ∧
        stateOk (packFacts (if key = k then step (unpack last facts duties) tag x y z t
            else unpack last facts duties))
          (packDuties (if key = k then step (unpack last facts duties) tag x y z t
            else unpack last facts duties)) = true ∧
        ∀ w ∈ [(outage k last facts duties key tag x y z t).2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.2.2.2.2.1,
          (outage k last facts duties key tag x y z t).2.2.2.2.2.2.2.2.2], w ≠ 0) := by
  constructor
  · intro r
    unfold outage
    rw [ite_eq_left]
    rcases r with r | r | r | r <;> simp [r]
  · intro r
    simp only [OutageRefused, not_or, Bool.not_eq_false] at r
    obtain ⟨hk, he, ok, ao⟩ := r
    have c : (k == 0 || key == 0 || !stateOk facts duties || !actOk tag x y z) = false := by
      simp [hk, he, ok, ao]
    have fit : Fits (if key = k then step (unpack last facts duties) tag x y z t
        else unpack last facts duties) := by
      split
      · exact fits_step (fits_unpack ok) tag (act_bounds ao).1 (act_bounds ao).2 z t
      · exact fits_unpack ok
    have e : outage k last facts duties key tag x y z t =
        results (if key = k then step (unpack last facts duties) tag x y z t
          else unpack last facts duties) := by
      unfold outage
      rw [ite_eq_right (by rw [c]; decide)]
      by_cases ek : key = k <;> simp [ek, results]
    refine ⟨e, (unpack_pack fit).2, ?_⟩
    rw [e]
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := findings_ne
      (if key = k then step (unpack last facts duties) tag x y z t else unpack last facts duties)
    simp only [results, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- The words that `permit` refuses: either word not a code from 1 to 5. -/
def PermitRefused (c a : UInt64) : Prop := c = 0 ∨ c > 5 ∨ a = 0 ∨ a > 5

theorem permit_cases : ∀ b₁ b₂ b₃ : Bool,
    (if b₁ = true then (1 : UInt64) else if b₂ = true then 2 else if b₃ = true then 5 else 4) ≠ 0 ∧
      ((if b₁ = true then (1 : UInt64) else if b₂ = true then 2 else if b₃ = true then 5
        else 4) = 1 ↔ b₁ = true) := by
  decide

theorem permit_words_arbitrary (c a : UInt64) :
    (permit c a = 0 ↔ PermitRefused c a) ∧
      (permit c a = 1 ↔ ¬PermitRefused c a ∧ c = 1 ∧ a = 1) := by
  by_cases r : PermitRefused c a
  · have e : permit c a = 0 := by
      unfold permit
      rw [ite_eq_left]
      rcases r with r | r | r | r <;> simp [r]
    rw [e]
    exact ⟨iff_of_true rfl r, iff_of_false (by decide) (fun h => h.1 r)⟩
  · have r' : (c == 0 || decide (c > 5) || a == 0 || decide (a > 5)) = false := by
      simp only [PermitRefused, not_or] at r
      simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    have e : permit c a = if (c == 1 && a == 1) = true then 1
        else if (c == 2 || a == 2) = true then 2
        else if (c == 5 || a == 5) = true then 5 else 4 := by
      unfold permit
      rw [ite_eq_right (by rw [r']; decide)]
    obtain ⟨ne, one⟩ := permit_cases (c == 1 && a == 1) (c == 2 || a == 2) (c == 5 || a == 5)
    rw [e]
    refine ⟨iff_of_false ne r, ?_⟩
    rw [one]
    simp [r]

/-- Arbitrary words: the refused words, that a refused call returns the state words as received
with findings 0, and that an accepted call returns state words that the export accepts again,
the results of the change's step on the event of its own key and of no step on another key, and
nonzero findings; and the permit word's refusal and its value 1. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ k last facts duties key tag x y z t,
      Answers mod env store 13 [k, last, facts, duties, key, tag, x, y, z, t] Ten.words fun out =>
        (OutageRefused k key facts duties tag x y z →
          out = (last, facts, duties, 0, 0, 0, 0, 0, 0, 0)) ∧
        (¬OutageRefused k key facts duties tag x y z →
          out = results (if key = k then step (unpack last facts duties) tag x y z t
            else unpack last facts duties) ∧
          stateOk out.2.1 out.2.2.1 = true ∧
          ∀ w ∈ [out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1,
            out.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2], w ≠ 0)) ∧
    (∀ c a, Answers mod env store 14 [c, a] One.words fun out =>
      (out = 0 ↔ PermitRefused c a) ∧ (out = 1 ↔ ¬PermitRefused c a ∧ c = 1 ∧ a = 1))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun k last facts duties key tag x y z t =>
      answers_of (outage_call env store k last facts duties key tag x y z t) ?_,
    fun c a => answers_of (permit_call env store c a) (permit_words_arbitrary c a)⟩
  have w := outage_words_arbitrary k last facts duties key tag x y z t
  refine ⟨w.1, fun r => ?_⟩
  obtain ⟨e, ok, ne⟩ := w.2 r
  refine ⟨e, ?_, ne⟩
  rw [e]
  exact ok

/-! ## Calls over streams -/

theorem outageWords_snoc (k : UInt64) (es : List Event) (e : Event) :
    outageWords k (es ++ [e]) = outage k (outageWords k es).1 (outageWords k es).2.1
      (outageWords k es).2.2.1 e.key e.act.tag e.act.x e.act.y e.act.z e.time := by
  simp [outageWords, List.foldl_append]

/-- Calls over streams.  On the words of the change `k` after any earlier events with positive
keys, from three zeros, the call for an event with a positive key returns the words after all of
them, and its findings are the codes of `Carriers`, `Content`, `Closure`, `Inspector`,
`Operations`, `Available`, and `Closed` of the change's record so far. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : UInt64), k ≠ 0 →
    ∀ (es : List Event), (∀ e ∈ es, e.key ≠ 0) → ∀ (e : Event), e.key ≠ 0 →
      Answers mod env store 13
        [k, (outageWords k es).1, (outageWords k es).2.1, (outageWords k es).2.2.1, e.key,
          e.act.tag, e.act.x, e.act.y, e.act.z, e.time] Ten.words
        fun out => out = outageWords k (es ++ [e]) ∧ ∀ o,
          (out.2.2.2.1 = o.code ↔ Carriers (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.1 = o.code ↔ Content (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.2.1 = o.code ↔ Closure (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.2.2.1 = o.code ↔ Inspector (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.2.2.2.1 = o.code ↔ Operations (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.2.2.2.2.1 = o.code ↔ Available (recordOf k (es ++ [e])) o) ∧
          (out.2.2.2.2.2.2.2.2.2 = o.code ↔ Closed (recordOf k (es ++ [e])) o)

theorem series : Series compiled.module := by
  intro env store k hk es keys e he
  refine answers_of (outage_call env store _ _ _ _ _ _ _ _ _ _) ⟨(outageWords_snoc k es e).symm, ?_⟩
  rw [← outageWords_snoc]
  exact outage_findings hk (es ++ [e]) (fun x m => by
    rcases List.mem_append.mp m with m | m
    · exact keys x m
    · rw [List.mem_singleton.mp m]
      exact he)

open Demos.ATC.Rescue (Operation ready conditionsRun Change Change.Valid Change.words) in
open Demos.ATC.Rescue.Words (capability) in
/-- A proposed air carrier operation over the two compiled modules, for any operational record,
any outage stream, and any positive keys `ks` that include the key of every event of the stream.
The call of `capability` of `rescue` with the operation's item on the conditions word replies the
code of `Rescue.Operation` with the conditions in force.  The calls of `permit` of `outage` fold
the `available` words of the keys from 1: each call takes the word that the previous call
returned, and the last word is the code of `Capability` of the stream.  The call of `permit` with
the coverage reply and that word replies the code of `Proposal`: 1 exactly when the coverage is
met and the capability of every change of the stream is available. -/
def Joint (rescue outage : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (rs : List Change) (r l p : Option Nat),
    (Change.operation r l p).Valid → ∀ (es : List Event), (∀ e ∈ es, e.key ≠ 0) →
    ∀ (ks : List UInt64), (∀ k ∈ ks, k ≠ 0) → (∀ e ∈ es, e.key ∈ ks) →
      Demos.ATC.Rescue.Words.Answers rescue env store 13
        [conditionsRun rs, (Change.operation r l p).words.1, (Change.operation r l p).words.2.1,
          (Change.operation r l p).words.2.2.1, (Change.operation r l p).words.2.2.2]
        Demos.ATC.Rescue.Words.Two.words
        (fun out => ∀ o, out.2 = o.code ↔ Operation r l p (ready rs) o) ∧
      (∀ pre k post, ks = pre ++ k :: post →
        Returned outage env store 14 [capWord pre es, (outageWords k es).2.2.2.2.2.2.2.2.1]
          (One.words (capWord (pre ++ [k]) es))) ∧
      (∀ o, capWord ks es = o.code ↔ Capability es o) ∧
      Answers outage env store 14
        [(capability (conditionsRun rs) (Change.operation r l p).words.1
            (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
            (Change.operation r l p).words.2.2.2).2,
          capWord ks es] One.words
        (fun out => ∀ o, out = o.code ↔ Proposal (Operation r l p (ready rs)) (Capability es) o)

theorem capWord_snoc (pre : List UInt64) (k : UInt64) (es : List Event) :
    capWord (pre ++ [k]) es = permit (capWord pre es) (outageWords k es).2.2.2.2.2.2.2.2.1 := by
  simp [capWord, List.foldl_append]

theorem joint_calls : Joint Demos.ATC.Rescue.Words.compiled.module compiled.module := by
  intro env store rs r l p valid es keys ks hks cover
  refine ⟨Demos.ATC.Rescue.Words.answers_of
      (Demos.ATC.Rescue.Words.capability_call env store _ _ _ _ _)
      (Demos.ATC.Rescue.capability_reply rs (.operation r l p) valid),
    fun pre k _ _ => ?_, capability_word keys hks cover,
    answers_of (permit_call env store _ _) (joint rs r l p valid keys hks cover)⟩
  rw [capWord_snoc]
  exact permit_call env store _ _

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "outage", 13), (0, "permit", 14),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "outage" = some 13 ∧ mod.findExport "permit" = some 14 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 10 .i64, List.replicate 10 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store k last facts duties key tag x y z t,
      Returned mod env store 13 [k, last, facts, duties, key, tag, x, y, z, t]
        (Ten.words (outage k last facts duties key tag x y z t))) ∧
    (∀ env store c a, Returned mod env store 14 [c, a] (One.words (permit c a)))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, outage_call, permit_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms outage_call
#print axioms permit_call
#print axioms behavior
#print axioms series
#print axioms joint_calls
#print axioms interface

end Demos.ATC.Outage.Words
