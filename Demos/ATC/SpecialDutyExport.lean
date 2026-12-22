module

public import Demos.ATC.SpecialDutyVerified
public import Verified.Call

@[expose] public section

/-! The exports of `atcSpecialDuty.wasm`.  Every export takes an identity word first and returns
it first, then a code.  Words are listed in host order.

| Export | Index | Arguments | Results |
|---|---|---|---|
| `duty` | 20 | id, tag, applicable, addressed, first, second, closed, complete | id, code |
| `prefer` | 21 | id, context, extended, feasible, issued | id, code |
| `follow` | 22 | id, state, complete, line-up instruction (4), observation (5) | id, code, state |
| `finding` | 23 | id, state, complete | id, code |

`Demos.ATC.SpecialDuty.Meaning` states the answer of every valid `duty` and `prefer` call and
code 0 for every invalid call.  `Demos.ATC.SpecialDuty.Series` covers a host that starts from
state word 0, makes one `follow` call per observation in record order with its tag 1 to 5 and
its plane, visit, lane, and instruction words, keeps the line-up words fixed, and passes back
each returned state word.  The call for each observation returns the finding of the record up to
it and the state word for the next call, and `finding` on the stored state returns the finding
of the whole record.  Flag 1 means a complete record.  Flags 0 and 1 give the same state words,
so `finding` may take a flag that the host learned after the last `follow`.  Every call keeps
the store, and the call's identity word is arbitrary.  The meaning of the answers rests on the
assumptions of `Demos.ATC.SpecialDutySpec`. -/

namespace Demos.ATC.SpecialDuty

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

def Delivery.list (f : Delivery UInt64) : List UInt64 :=
  [f.applicable, f.addressed, f.first, f.second, f.closed, f.complete]

def Choice.list (f : Choice UInt64) : List UInt64 := [f.context, f.extended, f.feasible, f.issued]

def Luaw.list (d : Luaw) : List UInt64 := [d.plane, d.visit, d.lane, d.instruction]

def NoteWords.list (n : NoteWords) : List UInt64 := n.act :: n.about.list

def Reply.list (r : Reply) : List UInt64 := [r.id, r.code]

def FollowReply.list (r : FollowReply) : List UInt64 := [r.id, r.code, r.state]

/-! Calls. -/

theorem call_duty (env : HostEnv Unit) (store : Store Unit) (id tag : UInt64)
    (f : Delivery UInt64) :
    Returned compiled.module env store 20 ([id, tag] ++ f.list) (duty id tag f).list := by
  have h := compiled.duty.pure env store (id, tag, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_prefer (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (f : Choice UInt64) :
    Returned compiled.module env store 21 ([id] ++ f.list) (prefer id f).list := by
  have h := compiled.prefer.pure env store (id, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_follow (env : HostEnv Unit) (store : Store Unit) (id state complete : UInt64)
    (d : Luaw) (n : NoteWords) :
    Returned compiled.module env store 22 ([id, state, complete] ++ d.list ++ n.list)
      (follow id state complete d n).list := by
  have h := compiled.follow.pure env store (id, state, complete, d, n)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_finding (env : HostEnv Unit) (store : Store Unit) (id state complete : UInt64) :
    Returned compiled.module env store 23 [id, state, complete]
      (finding id state complete).list := by
  have h := compiled.finding.pure env store (id, state, complete)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! The meaning of each call. -/

/-- Every valid `duty` and `prefer` call returns the specification's answer on the decoded
facts, which is unique, and every invalid call of each export returns code 0, with the state word
as received for `follow`. -/
def Meaning (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ id tag (f : Delivery UInt64), 1 ≤ tag → tag ≤ 6 → dutyValid f = true →
      ∃ c, Answer ((dutyFacts f).Admits (dutyOf tag)) (Delivery.outcome (dutyOf tag)) c ∧
        (∀ c', Answer ((dutyFacts f).Admits (dutyOf tag)) (Delivery.outcome (dutyOf tag)) c' →
          c' = c) ∧
        Returned mod env store 20 ([id, tag] ++ f.list) [id, codeWord c]) ∧
    (∀ id tag (f : Delivery UInt64), ¬ (1 ≤ tag ∧ tag ≤ 6 ∧ dutyValid f = true) →
      Returned mod env store 20 ([id, tag] ++ f.list) [id, 0]) ∧
    (∀ id (f : Choice UInt64), choiceValid f = true →
      ∃ c, Answer (choiceFacts f).Admits Choice.outcome c ∧
        (∀ c', Answer (choiceFacts f).Admits Choice.outcome c' → c' = c) ∧
        Returned mod env store 21 ([id] ++ f.list) [id, codeWord c]) ∧
    (∀ id (f : Choice UInt64), choiceValid f = false →
      Returned mod env store 21 ([id] ++ f.list) [id, 0]) ∧
    (∀ id state complete (d : Luaw) (n : NoteWords),
      ¬ (state ≤ 2 ∧ complete ≤ 1 ∧ 1 ≤ n.act ∧ n.act ≤ 5) →
      Returned mod env store 22 ([id, state, complete] ++ d.list ++ n.list) [id, 0, state]) ∧
    (∀ id state complete, ¬ (state ≤ 2 ∧ complete ≤ 1) →
      Returned mod env store 23 [id, state, complete] [id, 0])

theorem meaning : Meaning compiled.module := by
  intro env store
  refine ⟨fun id tag f h₁ h₂ hv => ?_, fun id tag f n => ?_, fun id f hv => ?_,
    fun id f hv => ?_, fun id s k d n bad => ?_, fun id s k bad => ?_⟩
  · refine ⟨judge (dutyOf tag) (dutyFacts f), (judge_iff _ _ _).mp rfl,
      fun c' a => ((judge_iff _ _ _).mpr a).symm, ?_⟩
    have call := call_duty env store id tag f
    rwa [show (duty id tag f).list = [id, codeWord (judge (dutyOf tag) (dutyFacts f))] by
      simp [duty, Reply.list, h₁, h₂, hv]] at call
  · have call := call_duty env store id tag f
    rwa [show (duty id tag f).list = [id, 0] by
      simp only [duty, Reply.list]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd ⟨h.1.1, h.1.2, h.2⟩ n
      · rfl] at call
  · refine ⟨weigh (choiceFacts f), (weigh_iff _ _).mp rfl,
      fun c' a => ((weigh_iff _ _).mpr a).symm, ?_⟩
    have call := call_prefer env store id f
    rwa [show (prefer id f).list = [id, codeWord (weigh (choiceFacts f))] by
      simp [prefer, Reply.list, hv]] at call
  · have call := call_prefer env store id f
    rwa [show (prefer id f).list = [id, 0] by simp [prefer, Reply.list, hv]] at call
  · have call := call_follow env store id s k d n
    rwa [show (follow id s k d n).list = [id, 0, s] by
      simp only [follow, FollowReply.list]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩ bad
      · rfl] at call
  · have call := call_finding env store id s k
    rwa [show (finding id s k).list = [id, 0] by
      simp only [finding, Reply.list]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd h bad
      · rfl] at call

/-! The host's calls over a record of the follow-up. -/

def actTag : Act → UInt64
  | .takeoff => 1
  | .clearance => 2
  | .reminder => 3
  | .message => 4
  | .closure => 5

/-- The words of an observation. -/
def noteWords (n : Note) : NoteWords := ⟨actTag n.act, n.about⟩

def flagWord (b : Bool) : UInt64 := if b then 1 else 0

/-- The state word after a record. -/
def stateOf (d : Luaw) (l : List Note) : UInt64 := phaseWord (l.foldl (advance d) .waiting)

/-- For every line-up instruction, record, and completeness, the `follow` call for each
observation, on the state word after the observations before it, returns the finding of the
record up to and including it and the state word after it.  `finding` on the state word after
the record returns the finding of the record. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (d : Luaw) (l : List Note) (complete : Bool),
    (∀ pre n post, l = pre ++ n :: post → ∀ i, ∃ c, Finding d (pre ++ [n]) complete c ∧
      Returned mod env store 22
        ([i, stateOf d pre, flagWord complete] ++ d.list ++ (noteWords n).list)
        [i, codeWord c, stateOf d (pre ++ [n])]) ∧
    ∀ i, ∃ c, Finding d l complete c ∧
      Returned mod env store 23 [i, stateOf d l, flagWord complete] [i, codeWord c]

theorem phaseOf_word (p : Phase) : phaseOf (phaseWord p) = p := by cases p <;> rfl

theorem phaseWord_le (p : Phase) : phaseWord p ≤ 2 := by cases p <;> decide

theorem actOf_tag (a : Act) : actOf (actTag a) = a := by cases a <;> rfl

theorem flag_eq (b : Bool) : (flagWord b == 1) = b := by cases b <;> rfl

theorem flagWord_le (b : Bool) : flagWord b ≤ 1 := by cases b <;> decide

theorem series : Series compiled.module := by
  intro env store d l complete
  refine ⟨fun pre n post _ i => ⟨monitor d (pre ++ [n]) complete,
    (monitor_iff _ _ _ _).mp rfl, ?_⟩, fun i => ⟨monitor d l complete,
    (monitor_iff _ _ _ _).mp rfl, ?_⟩⟩
  · have call := call_follow env store i (stateOf d pre) (flagWord complete) d (noteWords n)
    have tag : 1 ≤ actTag n.act ∧ actTag n.act ≤ 5 := by cases n.act <;> decide
    rwa [show (follow i (stateOf d pre) (flagWord complete) d (noteWords n)).list =
        [i, codeWord (monitor d (pre ++ [n]) complete), stateOf d (pre ++ [n])] by
      simp [follow, FollowReply.list, stateOf, monitor, noteWords, phaseWord_le, flagWord_le,
        tag, phaseOf_word, actOf_tag, flag_eq]] at call
  · have call := call_finding env store i (stateOf d l) (flagWord complete)
    rwa [show (finding i (stateOf d l) (flagWord complete)).list =
        [i, codeWord (monitor d l complete)] by
      simp [finding, Reply.list, stateOf, monitor, phaseWord_le, flagWord_le, phaseOf_word,
        flag_eq]] at call

/-! The interface. -/

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "duty", 20), (0, "prefer", 21), (0, "follow", 22),
    (0, "finding", 23), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "duty" = some 20 ∧ mod.findExport "prefer" = some 21 ∧
    mod.findExport "follow" = some 22 ∧ mod.findExport "finding" = some 23 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 8 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 12 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 3 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! Compiled examples. -/

/-- Calls of the compiled module.  A hold without its reason after closure on a complete record
is failed (code 2), and pending (3) while the opportunity is open.  An altitude limit with a wrong
addressee is failed, and an omitted caution on an incomplete record is unknown (4).  A feasible
clearance issued in lieu of extended taxi is met (1).  With feasibility unknown and no clearance
the preference is unknown, and with feasibility excluded it is outside scope (6).  For floatplane
41, visit 2, lane 7, and instruction 900, a reminder keeps the follow-up pending, and a closure
of instruction 901 changes nothing.  The matching closure makes it failed for a complete record,
a later takeoff clearance leaves it failed, and `finding` on the closed state is unknown for an
incomplete record.  A duty tag 7, a fact word 4, an observation tag 6, and a state word 3 are
invalid (code 0). -/
theorem examples (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 20 [301, 6, 1, 1, 1, 2, 1, 1] [301, 2] ∧
    Returned compiled.module env store 20 [302, 6, 1, 1, 1, 2, 2, 1] [302, 3] ∧
    Returned compiled.module env store 20 [303, 3, 1, 2, 1, 0, 1, 1] [303, 2] ∧
    Returned compiled.module env store 20 [304, 4, 1, 1, 2, 0, 1, 2] [304, 4] ∧
    Returned compiled.module env store 21 [305, 1, 1, 1, 1] [305, 1] ∧
    Returned compiled.module env store 21 [306, 1, 1, 0, 2] [306, 4] ∧
    Returned compiled.module env store 21 [307, 1, 1, 2, 2] [307, 6] ∧
    Returned compiled.module env store 22 [308, 0, 1, 41, 2, 7, 900, 3, 41, 2, 7, 900]
      [308, 3, 0] ∧
    Returned compiled.module env store 22 [309, 0, 1, 41, 2, 7, 900, 5, 41, 2, 7, 901]
      [309, 3, 0] ∧
    Returned compiled.module env store 22 [310, 0, 1, 41, 2, 7, 900, 5, 41, 2, 7, 900]
      [310, 2, 2] ∧
    Returned compiled.module env store 22 [311, 2, 1, 41, 2, 7, 900, 1, 41, 2, 7, 900]
      [311, 2, 2] ∧
    Returned compiled.module env store 23 [312, 2, 0] [312, 4] ∧
    Returned compiled.module env store 20 [313, 7, 1, 1, 1, 1, 1, 1] [313, 0] ∧
    Returned compiled.module env store 21 [314, 1, 1, 4, 1] [314, 0] ∧
    Returned compiled.module env store 22 [315, 0, 1, 41, 2, 7, 900, 6, 41, 2, 7, 900]
      [315, 0, 0] ∧
    Returned compiled.module env store 23 [316, 3, 1] [316, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact call_duty env store 301 6 ⟨1, 1, 1, 2, 1, 1⟩
  · exact call_duty env store 302 6 ⟨1, 1, 1, 2, 2, 1⟩
  · exact call_duty env store 303 3 ⟨1, 2, 1, 0, 1, 1⟩
  · exact call_duty env store 304 4 ⟨1, 1, 2, 0, 1, 2⟩
  · exact call_prefer env store 305 ⟨1, 1, 1, 1⟩
  · exact call_prefer env store 306 ⟨1, 1, 0, 2⟩
  · exact call_prefer env store 307 ⟨1, 1, 2, 2⟩
  · exact call_follow env store 308 0 1 ⟨41, 2, 7, 900⟩ ⟨3, ⟨41, 2, 7, 900⟩⟩
  · exact call_follow env store 309 0 1 ⟨41, 2, 7, 900⟩ ⟨5, ⟨41, 2, 7, 901⟩⟩
  · exact call_follow env store 310 0 1 ⟨41, 2, 7, 900⟩ ⟨5, ⟨41, 2, 7, 900⟩⟩
  · exact call_follow env store 311 2 1 ⟨41, 2, 7, 900⟩ ⟨1, ⟨41, 2, 7, 900⟩⟩
  · exact call_finding env store 312 2 0
  · exact call_duty env store 313 7 ⟨1, 1, 1, 1, 1, 1⟩
  · exact call_prefer env store 314 ⟨1, 1, 4, 1⟩
  · exact call_follow env store 315 0 1 ⟨41, 2, 7, 900⟩ ⟨6, ⟨41, 2, 7, 900⟩⟩
  · exact call_finding env store 316 3 1

#print axioms call_duty
#print axioms call_prefer
#print axioms call_follow
#print axioms call_finding
#print axioms meaning
#print axioms series
#print axioms interface
#print axioms examples

end Demos.ATC.SpecialDuty
