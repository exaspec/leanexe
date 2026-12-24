module

public import Demos.ATC.ReopeningVerified
public import Demos.ATC.Reopening
public import Verified.Call

@[expose] public section

/-! This module states the meaning of the export of `atcReopening.wasm`.  The table lists its
arguments and results in host order.  The seven findings are, in order, authority, matching,
selector, coordination, wind, procedures, and factors, and every call keeps the store.

| Export | Index | Arguments | Results |
|---|---|---|---|
| `step` | 6 | closed, current, kind, proposed, seven findings | code, closed, version |

`Demos.ATC.Reopening.Behavior` states the reply of every call on its raw words by `Answer`.
`Demos.ATC.Reopening.Series` covers a host that starts from the state words 0 and 0, calls `step`
once for each proposal in observation order with the proposal's words, possibly with malformed
calls before, between, or after the proposals, and passes back the closure and version words of
each reply.  The history that the host builds from the returned codes is annotated at every
prefix, the trace's state words represent it, and it is the only annotated history of its
proposals.  The
meaning of the answers rests on the assumptions of `Demos.ATC.ReopeningSpec`. -/

namespace Demos.ATC.Reopening

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in host
order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

def Reply.list (r : Reply) : List UInt64 := [r.code, r.closed, r.version]

theorem call_step (env : HostEnv Unit) (store : Store Unit) (c v k p a m s o w r f : UInt64) :
    Returned compiled.module env store 6 [c, v, k, p, a, m, s, o, w, r, f]
      (step c v k p a m s o w r f).list := by
  have h := compiled.step.pure env store (c, v, k, p, a, m, s, o, w, r, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem map_i64_inj : ∀ {l l' : List UInt64}, l.map Value.i64 = l'.map Value.i64 → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Value.i64.injEq] at h
    rw [h.1, map_i64_inj h.2]

/-- A call returns one list of words. -/
theorem returned_unique {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit} {k : Nat}
    {args res res' : List UInt64} (r : Returned mod env store k args res)
    (r' : Returned mod env store k args res') : res = res' := by
  obtain ⟨N, hN⟩ := r
  obtain ⟨N', hN'⟩ := r'
  rcases hN (max N N') (Nat.le_max_left _ _) with ⟨vs, st, run, -, e⟩ | trap
  · rcases hN' (max N N') (Nat.le_max_right _ _) with ⟨vs', st', run', -, e'⟩ | trap'
    · have same := run.symm.trans run'
      injection same with hv
      rw [e, e'] at hv
      exact map_i64_inj (List.reverse_inj.mp hv)
    · simp [Trapped] at trap'
  · simp [Trapped] at trap

/-! The meaning of each call. -/

/-- Every call on every word returns the reply that `Answer` states, which is unique, and keeps
the store. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (c v k p a m s o w r f : UInt64),
    ∃ code closed version, Answer c v k p a m s o w r f (code, closed, version) ∧
      (∀ out, Answer c v k p a m s o w r f out → out = (code, closed, version)) ∧
      Returned mod env store 6 [c, v, k, p, a, m, s, o, w, r, f] [code, closed, version]

theorem behavior : Behavior compiled.module := by
  intro env store c v k p a m s o w r f
  exact ⟨_, _, _, step_answer c v k p a m s o w r f, fun _ ans => answer_unique ans,
    call_step env store c v k p a m s o w r f⟩

/-! The host's calls over a history of proposals. -/

/-- The trace that a host builds from the calls of `mod`: from the state words 0 and 0, each
proposal's call on the state words of the reply before it, and the proposal with the decision
whose word the call returned.  A call that returns code 0 adds no entry, and the host continues
with the state words that it returned. -/
inductive Traced (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    List Proposal → List Entry → UInt64 → UInt64 → Prop
  | nil : Traced mod env store [] [] 0 0
  | snoc {l : List Proposal} {h : List Entry} {c v : UInt64} {p : Proposal} {d : Decision}
      {c' v' : UInt64} : Traced mod env store l h c v →
      Returned mod env store 6 ([c, v] ++ p.words) [d.word, c', v'] →
      Traced mod env store (l ++ [p]) (h ++ [(p, d)]) c' v'
  | skip {l : List Proposal} {h : List Entry} {c v c' v' : UInt64}
      (k q a m s o w r f : UInt64) : Traced mod env store l h c v →
      Returned mod env store 6 [c, v, k, q, a, m, s, o, w, r, f] [0, c', v'] →
      Traced mod env store l h c' v'

/-- Every list of proposals has a trace.  The history of every trace, with or without malformed
calls before, between, or after its proposals, is annotated, has the same proposals, and is
represented by the trace's state words.  That history is the only annotated history of its
proposals. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (l : List Proposal),
    (∃ h c v, Traced mod env store l h c v) ∧
    ∀ h c v, Traced mod env store l h c v →
      Annotated h ∧ h.map Prod.fst = l ∧ Represents h c v ∧
        ∀ h', Annotated h' → h'.map Prod.fst = l → h' = h

theorem call_apply (env : HostEnv Unit) (store : Store Unit) (c v : UInt64) (p : Proposal) :
    Returned compiled.module env store 6 ([c, v] ++ p.words) (apply c v p).list :=
  call_step env store _ _ _ _ _ _ _ _ _ _ _

theorem Decision.word_inj {d d' : Decision} (e : d.word = d'.word) : d = d' := by
  cases d <;> cases d' <;> first | rfl | exact absurd e (by decide)

theorem traced_sound {env : HostEnv Unit} {store : Store Unit} {l : List Proposal}
    {h : List Entry} {c v : UInt64} (t : Traced compiled.module env store l h c v) :
    Annotated h ∧ h.map Prod.fst = l ∧ Represents h c v := by
  induction t with
  | nil => exact ⟨annotated_nil, rfl, represents_nil⟩
  | @snoc l h c v p d c' v' _ r ih =>
    obtain ⟨ann, same, rep⟩ := ih
    obtain ⟨d₀, legal, code, rep'⟩ := apply_legal rep p
    have eq := returned_unique r (call_apply env store c v p)
    simp only [Reply.list, List.cons.injEq, and_true] at eq
    obtain ⟨hd, hc, hv⟩ := eq
    rw [code] at hd
    rw [Decision.word_inj hd, hc, hv]
    exact ⟨(annotated_concat _ _).mpr ⟨ann, legal⟩, by simp [same], rep'⟩
  | @skip l h c v c' v' k q a m s o w r f _ ran ih =>
    have eq := returned_unique ran (call_step env store c v k q a m s o w r f)
    simp only [Reply.list, List.cons.injEq, and_true] at eq
    obtain ⟨zero, hc, hv⟩ := eq
    have bad := ((code_iff c v k q a m s o w r f).1).mp zero.symm
    have e := parts ((step_answer c v k q a m s o w r f).1 bad)
    rw [hc, hv, e.2.1, e.2.2]
    exact ih

theorem series : Series compiled.module := by
  intro env store l
  refine ⟨?_, fun h c v t => ?_⟩
  · induction l using Demos.ATC.Issued.concat_induction with
    | nil => exact ⟨[], 0, 0, .nil⟩
    | concat l p ih =>
      obtain ⟨h, c, v, t⟩ := ih
      obtain ⟨d, -, code, -⟩ := apply_legal (traced_sound t).2.2 p
      have r := call_apply env store c v p
      rw [Reply.list, code] at r
      exact ⟨_, _, _, .snoc t r⟩
  · obtain ⟨ann, same, rep⟩ := traced_sound t
    exact ⟨ann, same, rep, fun h' ann' same' => annotated_unique ann' ann (by rw [same, same'])⟩

/-- On every trace of the compiled module, after a closing report and through entries without
a forwarded reopening, the closure word is 1 and every active direction is withheld. -/
theorem trace_closure {env : HostEnv Unit} {store : Store Unit} {l : List Proposal}
    {h before after : List Entry} {e : Entry} {c v : UInt64}
    (t : Traced compiled.module env store l h c v) (eq : h = before ++ e :: after)
    (closing : e.1.kind = .closing) (none : ∀ x ∈ after, ¬ Reopened x) :
    c = 1 ∧ ∀ x ∈ after, x.1.kind = .active → x.2 = .withhold := by
  obtain ⟨ann, -, rep⟩ := traced_sound t
  obtain ⟨closed, rest⟩ := closure_persists ann eq closing none
  exact ⟨rep.2.1.mpr (by rw [eq]; exact closed after [] (by simp)), rest⟩

/-- On every trace of the compiled module whose forwarded versions the Conditions history `hc`
carries for the runway's condition `cond`, the version word is the Conditions monitor's version
of that condition. -/
theorem trace_version {κ : Type} [DecidableEq κ] {env : HostEnv Unit} {store : Store Unit}
    {l : List Proposal} {h : List Entry} {c v : UInt64} {hc : List (Conditions.Event κ)}
    {cond : κ} (t : Traced compiled.module env store l h c v) (carry : Carries hc cond h) :
    v = Conditions.version hc cond :=
  current_unique (traced_sound t).2.2.2.2 (carries_current carry)

/-! The interface. -/

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "step", 6), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "step" = some 6 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 11 .i64, List.replicate 3 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! Compiled examples. -/

/-- Calls of the compiled module, each on the state words that it names.  From the empty state (0
and 0), a closing report at version 5 closes the runway (code 1, state 1 and 5).  On the closed
state 1 and 5, an active direction at version 6 is withheld (code 2).  On the closed state 1 and 7,
a late closing report at version 3 is forwarded with the version kept at 7, and an unsafe status at
version 8, with every finding word 4, is forwarded with the closure kept.  On the closed state 1 and
8, a reopening with a failed authority, at the same version 8, or with pending factors is withheld,
and a reopening at version 9 with every finding met is forwarded and clears the closure (state 0 and
9).  On the open state 0 and 9, a replay of that reopening is withheld, and an active direction at
version 10 is forwarded.  On the closed state with the word below the top as version, a reopening at
the top word is forwarded, and on the closed state with the top word as version, a reopening at the
top word is withheld.  A finding word 6 in a position that a closing report does not read, a closure
word 2, and kind words 0 and 5 are malformed (code 0, state words returned as received). -/
theorem examples (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 6 [0, 0, 1, 5, 1, 1, 1, 1, 1, 1, 1] [1, 1, 5] ∧
    Returned compiled.module env store 6 [1, 5, 3, 6, 1, 1, 1, 1, 1, 1, 1] [2, 1, 5] ∧
    Returned compiled.module env store 6 [1, 7, 1, 3, 1, 1, 1, 1, 1, 1, 1] [1, 1, 7] ∧
    Returned compiled.module env store 6 [1, 7, 2, 8, 4, 4, 4, 4, 4, 4, 4] [1, 1, 8] ∧
    Returned compiled.module env store 6 [1, 8, 4, 9, 2, 1, 1, 1, 1, 1, 1] [2, 1, 8] ∧
    Returned compiled.module env store 6 [1, 8, 4, 8, 1, 1, 1, 1, 1, 1, 1] [2, 1, 8] ∧
    Returned compiled.module env store 6 [1, 8, 4, 9, 1, 1, 1, 1, 1, 1, 3] [2, 1, 8] ∧
    Returned compiled.module env store 6 [1, 8, 4, 9, 1, 1, 1, 1, 1, 1, 1] [1, 0, 9] ∧
    Returned compiled.module env store 6 [0, 9, 4, 9, 1, 1, 1, 1, 1, 1, 1] [2, 0, 9] ∧
    Returned compiled.module env store 6 [0, 9, 3, 10, 1, 1, 1, 1, 1, 1, 1] [1, 0, 10] ∧
    Returned compiled.module env store 6
      [1, 18446744073709551614, 4, 18446744073709551615, 1, 1, 1, 1, 1, 1, 1]
      [1, 0, 18446744073709551615] ∧
    Returned compiled.module env store 6
      [1, 18446744073709551615, 4, 18446744073709551615, 1, 1, 1, 1, 1, 1, 1]
      [2, 1, 18446744073709551615] ∧
    Returned compiled.module env store 6 [0, 0, 1, 5, 1, 1, 1, 1, 1, 1, 6] [0, 0, 0] ∧
    Returned compiled.module env store 6 [2, 4, 1, 5, 1, 1, 1, 1, 1, 1, 1] [0, 2, 4] ∧
    Returned compiled.module env store 6 [0, 4, 0, 5, 1, 1, 1, 1, 1, 1, 1] [0, 0, 4] ∧
    Returned compiled.module env store 6 [1, 4, 5, 5, 1, 1, 1, 1, 1, 1, 1] [0, 1, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact call_step env store 0 0 1 5 1 1 1 1 1 1 1
  · exact call_step env store 1 5 3 6 1 1 1 1 1 1 1
  · exact call_step env store 1 7 1 3 1 1 1 1 1 1 1
  · exact call_step env store 1 7 2 8 4 4 4 4 4 4 4
  · exact call_step env store 1 8 4 9 2 1 1 1 1 1 1
  · exact call_step env store 1 8 4 8 1 1 1 1 1 1 1
  · exact call_step env store 1 8 4 9 1 1 1 1 1 1 3
  · exact call_step env store 1 8 4 9 1 1 1 1 1 1 1
  · exact call_step env store 0 9 4 9 1 1 1 1 1 1 1
  · exact call_step env store 0 9 3 10 1 1 1 1 1 1 1
  · exact call_step env store 1 18446744073709551614 4 18446744073709551615 1 1 1 1 1 1 1
  · exact call_step env store 1 18446744073709551615 4 18446744073709551615 1 1 1 1 1 1 1
  · exact call_step env store 0 0 1 5 1 1 1 1 1 1 6
  · exact call_step env store 2 4 1 5 1 1 1 1 1 1 1
  · exact call_step env store 0 4 0 5 1 1 1 1 1 1 1
  · exact call_step env store 1 4 5 5 1 1 1 1 1 1 1

#print axioms call_step
#print axioms returned_unique
#print axioms behavior
#print axioms series
#print axioms trace_closure
#print axioms trace_version
#print axioms interface
#print axioms examples
#print axioms Demos.ATC.Reopening.step_answer
#print axioms Demos.ATC.Reopening.answer_unique
#print axioms Demos.ATC.Reopening.code_iff
#print axioms Demos.ATC.Reopening.reopening_code
#print axioms Demos.ATC.Reopening.annotate_spec
#print axioms Demos.ATC.Reopening.annotated_unique
#print axioms Demos.ATC.Reopening.closure_persists
#print axioms Demos.ATC.Reopening.reopening_needs_closure
#print axioms Demos.ATC.Reopening.closed_keeps
#print axioms Demos.ATC.Reopening.direction_keeps
#print axioms Demos.ATC.Reopening.withheld_keeps
#print axioms Demos.ATC.Reopening.forward_condition
#print axioms Demos.ATC.Reopening.carries_current
#print axioms Demos.ATC.Reopening.carries_forward
#print axioms Demos.ATC.Reopening.carries_withhold
#print axioms Demos.ATC.Reopening.carries_other
#print axioms Demos.ATC.Reopening.recovered_after
#print axioms Demos.ATC.Reopening.reopening_due
#print axioms Demos.ATC.Reopening.late_closure
#print axioms Demos.ATC.Reopening.opening_iff
#print axioms Demos.ATC.Reopening.fused_iff
#print axioms Demos.ATC.Reopening.fused_sound
#print axioms Demos.ATC.Reopening.fused_mono
#print axioms Demos.ATC.Reopening.factorsWord_met

end Demos.ATC.Reopening
