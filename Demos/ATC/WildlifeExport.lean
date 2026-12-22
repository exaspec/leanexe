module

public import Demos.ATC.WildlifeVerified
public import Demos.ATC.WildlifeCases
public import Verified.Call

@[expose] public section

/-! The exports of `atcWildlife.wasm`: `occurrence` (function 21), `plan` (30), `periodic` (36),
`event` (37), and `combine` (38), with the words of `Demos/ATC/Wildlife.lean`.  Every call keeps
the store.  `periodic` takes the chain state that the previous call of the same plan's chain
returns, and `combine` the composition that the previous call of the same fold returns.  Every
call of one chain or fold uses the same time of evaluation, and at each time of evaluation the
host replays it from 0, 0, 0 over every period of the plan or every row of the kind.

The theorems carry no premise on the host.  The host's obligations are the inputs that the module
documentation of `Demos/ATC/WildlifeSpec.lean` lists.  Each call returns the specification's
results for the words of a canonical row, and its malformed result for any other words.  The host
procedure of an episode, which composes these calls with folds of `combine` and with the links of
the specification, is `Demos.ATC.Wildlife.Cases.host`, documented in `Demos/ATC/WildlifeCases.lean`;
`Demos.ATC.Wildlife.Cases.chain_words` and `Demos.ATC.Wildlife.Cases.fold_rows` give the words
after the last call of a chain or a fold, and `episode_calls` states the procedure for every
episode of canonical rows.  The links between rows are functions of the specification and not
calls of this module. -/

namespace Demos.ATC.Wildlife

open Wasm LeanExe.Pipeline

def vals (ws : List UInt64) : List Value := ws.map Value.i64

/-! Occurrences. -/

/-- Every run of `occurrence` on the 15 argument words returns `out` and keeps the store. -/
def OccurrenceReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  Runs false env mod 21 store (vals ws).reverse fun final vs =>
    final = store ∧
      vs = (vals [out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1,
        out.2.2.2.2.2.2]).reverse

theorem occurrence_call (env : HostEnv Unit) (store : Store Unit)
    (key facts deadline status time consistent cites quality adeadline astatus atime sdeadline
      sstatus stime now : UInt64) :
    OccurrenceReturned compiled.module env store
      [key, facts, deadline, status, time, consistent, cites, quality, adeadline, astatus, atime,
        sdeadline, sstatus, stime, now]
      (occurrence key facts deadline status time consistent cites quality adeadline astatus atime
        sdeadline sstatus stime now) := by
  have h := compiled.occurrence.pure env store
    (key, facts, deadline, status, time, consistent, cites, quality, adeadline, astatus, atime,
      sdeadline, sstatus, stime, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 15 words of `occurrence`: words that are the words of no canonical occurrence give
0, 7, 7, 0, 7, 32, and 32, and the words of a canonical occurrence give its results. -/
def OccurrenceBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (key facts deadline status time consistent cites quality adeadline astatus atime sdeadline
      sstatus stime now : UInt64),
    ∃ out, OccurrenceReturned mod env store
        [key, facts, deadline, status, time, consistent, cites, quality, adeadline, astatus,
          atime, sdeadline, sstatus, stime, now] out ∧
      ((¬ ∃ o : Occurrence, o.Canonical now ∧ o.words = [key, facts, deadline, status, time,
          consistent, cites, quality, adeadline, astatus, atime, sdeadline, sstatus, stime]) →
        out = (0, 7, 7, 0, 7, 32, 32)) ∧
      ∀ o : Occurrence, o.Canonical now → o.words = [key, facts, deadline, status, time,
        consistent, cites, quality, adeadline, astatus, atime, sdeadline, sstatus, stime] →
        out = o.results now

theorem occurrence_behavior : OccurrenceBehavior compiled.module := by
  intro env store key facts deadline status time consistent cites quality adeadline astatus atime
    sdeadline sstatus stime now
  refine ⟨_, occurrence_call env store key facts deadline status time consistent cites quality
    adeadline astatus atime sdeadline sstatus stime now, occurrence_malformed, fun o ho e => ?_⟩
  simp only [Occurrence.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  exact occurrence_row o now ho

/-! Determinations and plans. -/

/-- Every run of `plan` on the 20 argument words returns `out` and keeps the store. -/
def PlanReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  Runs false env mod 30 store (vals ws).reverse fun final vs =>
    final = store ∧
      vs = (vals [out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1,
        out.2.2.2.2.2.2]).reverse

theorem plan_call (env : HostEnv Unit) (store : Store Unit)
    (key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime astatus atime
      ideadline istatus itime mdeadline mstatus mtime now : UInt64) :
    PlanReturned compiled.module env store
      [key, dstatus, dtime, dcites, bstatus, btime, cites, contents, sdeadline, sstatus, stime,
        astatus, atime, ideadline, istatus, itime, mdeadline, mstatus, mtime, now]
      (plan key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime astatus
        atime ideadline istatus itime mdeadline mstatus mtime now) := by
  have h := compiled.plan.pure env store
    (key, dstatus, dtime, dcites, bstatus, btime, cites, contents, sdeadline, sstatus, stime,
      astatus, atime, ideadline, istatus, itime, mdeadline, mstatus, mtime, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 20 words of `plan`: words that are the words of no canonical plan row give 7, 7, 7, 7,
7, 0, and 32, and the words of a canonical plan row give its results. -/
def PlanBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime astatus atime
      ideadline istatus itime mdeadline mstatus mtime now : UInt64),
    ∃ out, PlanReturned mod env store
        [key, dstatus, dtime, dcites, bstatus, btime, cites, contents, sdeadline, sstatus, stime,
          astatus, atime, ideadline, istatus, itime, mdeadline, mstatus, mtime, now] out ∧
      ((¬ ∃ p : Plan, p.Canonical now ∧ p.words = [key, dstatus, dtime, dcites, bstatus, btime,
          cites, contents, sdeadline, sstatus, stime, astatus, atime, ideadline, istatus, itime,
          mdeadline, mstatus, mtime]) → out = (7, 7, 7, 7, 7, 0, 32)) ∧
      ∀ p : Plan, p.Canonical now → p.words = [key, dstatus, dtime, dcites, bstatus, btime, cites,
        contents, sdeadline, sstatus, stime, astatus, atime, ideadline, istatus, itime, mdeadline,
        mstatus, mtime] → out = p.results now

theorem plan_behavior : PlanBehavior compiled.module := by
  intro env store key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime
    astatus atime ideadline istatus itime mdeadline mstatus mtime now
  refine ⟨_, plan_call env store key dstatus dtime dcites bstatus btime cites contents sdeadline
    sstatus stime astatus atime ideadline istatus itime mdeadline mstatus mtime now,
    plan_malformed, fun p hp e => ?_⟩
  simp only [Plan.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18,
    r19⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
  exact plan_row p now hp

/-! Periodic reviews. -/

/-- Every run of `periodic` returns `out` and keeps the store. -/
def PeriodicReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 36 store (vals ws).reverse fun final vs =>
    final = store ∧ vs = (vals [out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2]).reverse

theorem periodic_call (env : HostEnv Unit) (store : Store Unit)
    (e k w key cites coverage start deadline status time now : UInt64) :
    PeriodicReturned compiled.module env store
      [e, k, w, key, cites, coverage, start, deadline, status, time, now]
      (periodic e k w key cites coverage start deadline status time now) := by
  have h := compiled.periodic.pure env store
    (e, k, w, key, cites, coverage, start, deadline, status, time, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 11 words of `periodic`: words that are not those of a chain state and a canonical
review give the state 0, 0, 32, the finding 7, and 0, and the words of a chain state and a
canonical review give the next state's words, the period's finding, and the aspects' findings. -/
def PeriodicBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (e k w key cites coverage start deadline status time now : UInt64),
    ∃ out, PeriodicReturned mod env store
        [e, k, w, key, cites, coverage, start, deadline, status, time, now] out ∧
      ((¬ ∃ (r : Review) (c : Chain), r.Canonical now ∧ c.words = (e, k, w) ∧
          r.words = [cites, coverage, start, deadline, status, time]) →
        out = (0, 0, 32, 7, 0)) ∧
      ∀ (r : Review) (c : Chain), r.Canonical now → c.words = (e, k, w) →
        r.words = [cites, coverage, start, deadline, status, time] → out = r.results key c now

theorem periodic_behavior : PeriodicBehavior compiled.module := by
  intro env store e k w key cites coverage start deadline status time now
  refine ⟨_, periodic_call env store e k w key cites coverage start deadline status time now,
    periodic_malformed, fun r c hr hcw hrw => ?_⟩
  simp only [Review.words, List.cons.injEq, and_true] at hrw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrw
  subst r1 r2 r3 r4 r5 r6
  have he : e = c.words.1 := by rw [hcw]
  have hk : k = c.words.2.1 := by rw [hcw]
  have hw : w = c.words.2.2 := by rw [hcw]
  subst he hk hw
  exact periodic_row r key c now hr

/-- A host passes the state words that one call returns to the next call of the same plan's
chain. -/
def ChainCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (key now : UInt64) :
    Chain → List Review → Prop
  | _, [] => True
  | c, r :: rs =>
    PeriodicReturned mod env store
        [c.words.1, c.words.2.1, c.words.2.2, key, r.cites, r.word, r.start, r.due.deadline,
          r.due.act.status, r.due.act.time, now] (r.results key c now) ∧
      ChainCalls mod env store key now (c.step key r now) rs

/-- Every chain of review periods through the module's calls at one time of evaluation: from the
words of any chain state, each call on a canonical review returns the words of the
specification's next state and the period's findings, so that the state after the last call is
the words of `c.run key rs now` (`Demos.ATC.Wildlife.Cases.chain_words`).  A failure stays in
the state (`chain_failed_persists`), and a period after one whose review did not count is
inconsistent (`closed_chain`). -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (key now : UInt64) (c : Chain) (rs : List Review),
    (∀ r ∈ rs, r.Canonical now) → ChainCalls mod env store key now c rs

theorem series_calls : Series compiled.module := by
  intro env store key now c rs hrs
  induction rs generalizing c with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_, ih _ fun j m => hrs j (.tail _ m)⟩
    have e := periodic_call env store c.words.1 c.words.2.1 c.words.2.2 key r.cites r.word
      r.start r.due.deadline r.due.act.status r.due.act.time now
    rw [show periodic c.words.1 c.words.2.1 c.words.2.2 key r.cites r.word r.start
        r.due.deadline r.due.act.status r.due.act.time now = r.call key c now from rfl,
      periodic_row r key c now (hrs r (.head _))] at e
    exact e

/-! Event reviews. -/

/-- Every run of `event` returns `out` and keeps the store. -/
def EventReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 37 store (vals ws).reverse fun final vs =>
    final = store ∧ vs = (vals [out.1, out.2.1, out.2.2.1, out.2.2.2]).reverse

theorem event_call (env : HostEnv Unit) (store : Store Unit)
    (key facts inForce cites coverage start deadline status time now : UInt64) :
    EventReturned compiled.module env store
      [key, facts, inForce, cites, coverage, start, deadline, status, time, now]
      (event key facts inForce cites coverage start deadline status time now) := by
  have h := compiled.event.pure env store
    (key, facts, inForce, cites, coverage, start, deadline, status, time, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 10 words of `event`: words that are the words of no canonical event review give 7, 7,
0, and 32, and the words of a canonical event review give its results. -/
def EventBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (key facts inForce cites coverage start deadline status time now : UInt64),
    ∃ out, EventReturned mod env store
        [key, facts, inForce, cites, coverage, start, deadline, status, time, now] out ∧
      ((¬ ∃ e : EventReview, e.review.Canonical now ∧ e.words = [key, facts, inForce, cites,
          coverage, start, deadline, status, time]) → out = (7, 7, 0, 32)) ∧
      ∀ e : EventReview, e.review.Canonical now → e.words = [key, facts, inForce, cites, coverage,
        start, deadline, status, time] → out = e.results now

theorem event_behavior : EventBehavior compiled.module := by
  intro env store key facts inForce cites coverage start deadline status time now
  refine ⟨_, event_call env store key facts inForce cites coverage start deadline status time now,
    event_malformed, fun e he w => ?_⟩
  simp only [EventReview.words, List.cons.injEq, and_true] at w
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := w
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9
  exact event_row e now he

/-! Composition. -/

/-- Every run of `combine` returns `out` and keeps the store. -/
def CombineReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 38 store (vals ws).reverse fun final vs =>
    final = store ∧ vs = (vals [out.1, out.2.1, out.2.2]).reverse

theorem combine_call (env : HostEnv Unit) (store : Store Unit)
    (last known seen key bits : UInt64) :
    CombineReturned compiled.module env store [last, known, seen, key, bits]
      (combine last known seen key bits) := by
  have h := compiled.combine.pure env store (last, known, seen, key, bits)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 5 words of `combine`: words that are not those of a composition and a summary give
0, 0, 32, and the words of a composition and a summary give the composition after the row, or
0, 0, 32 when the key does not exceed the last key. -/
def CombineBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (last known seen key bits : UInt64),
    ∃ out, CombineReturned mod env store [last, known, seen, key, bits] out ∧
      ((¬ ∃ (t : Tally) (s : Summary), t.words = (last, known, seen) ∧ s.bits = bits) →
        out = (0, 0, 32)) ∧
      ∀ (t : Tally) (s : Summary), t.words = (last, known, seen) → s.bits = bits →
        out = t.results key s

theorem combine_behavior : CombineBehavior compiled.module := by
  intro env store last known seen key bits
  refine ⟨_, combine_call env store last known seen key bits, combine_malformed,
    fun t s ht hs => ?_⟩
  subst hs
  have he : last = t.words.1 := by rw [ht]
  have hk : known = t.words.2.1 := by rw [ht]
  have hw : seen = t.words.2.2 := by rw [ht]
  subst he hk hw
  exact tally_row t key s

/-- A host passes the composition that one call returns to the next call of the same fold.
After a refusal every later call returns 0, 0, 32. -/
def TallyCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    Option Tally → List (UInt64 × Summary) → Prop
  | _, [] => True
  | some t, r :: rs =>
    CombineReturned mod env store [t.words.1, t.words.2.1, t.words.2.2, r.1, r.2.bits]
        (t.results r.1 r.2) ∧
      TallyCalls mod env store (t.add r.1 r.2) rs
  | none, r :: rs =>
    CombineReturned mod env store [0, 0, 32, r.1, r.2.bits] (0, 0, 32) ∧
      TallyCalls mod env store none rs

/-- Every fold of rows through the module's calls from 0, 0, 0 follows `tally`: each call returns
the words of the composition after the row, and a refusal is final, so that the words after the
last call are those of `tally` (`Demos.ATC.Wildlife.Cases.fold_rows`). -/
def Tallies (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (rows : List (UInt64 × Summary)),
    TallyCalls mod env store (some Tally.initial) rows

theorem refused_calls (env : HostEnv Unit) (store : Store Unit) (rows : List (UInt64 × Summary)) :
    TallyCalls compiled.module env store none rows := by
  induction rows with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_, ih⟩
    have e := combine_call env store 0 0 32 r.1 r.2.bits
    rw [combine_malformed (fun ⟨t, s, ht, _⟩ => by
      have := bits_lt t.seen
      have h3 : t.seen.bits = 32 := congrArg (fun x => x.2.2) ht
      rw [h3] at this
      exact absurd this (by decide))] at e
    exact e

theorem tallies_calls : Tallies compiled.module := by
  intro env store rows
  suffices h : ∀ t, TallyCalls compiled.module env store (some t) rows from h _
  induction rows with
  | nil => intro t; trivial
  | cons r rs ih =>
    intro t
    refine ⟨?_, ?_⟩
    · have e := combine_call env store t.words.1 t.words.2.1 t.words.2.2 r.1 r.2.bits
      rw [show combine t.words.1 t.words.2.1 t.words.2.2 r.1 r.2.bits = t.call r.1 r.2 from rfl,
        tally_row t r.1 r.2] at e
      exact e
    · cases t.add r.1 r.2 with
      | none => exact refused_calls env store rs
      | some t' => exact ih t'

/-! The module. -/

/-- The behavior of every export. -/
def Behavior (mod : Wasm.Module) : Prop :=
  OccurrenceBehavior mod ∧ PlanBehavior mod ∧ PeriodicBehavior mod ∧ EventBehavior mod ∧
    CombineBehavior mod

theorem behavior : Behavior compiled.module :=
  ⟨occurrence_behavior, plan_behavior, periodic_behavior, event_behavior, combine_behavior⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "occurrence", 21), (0, "plan", 30),
    (0, "periodic", 36), (0, "event", 37), (0, "combine", 38), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "occurrence" = some 21 ∧ mod.findExport "plan" = some 30 ∧
    mod.findExport "periodic" = some 36 ∧ mod.findExport "event" = some 37 ∧
    mod.findExport "combine" = some 38 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 15 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[30]? =
      some ⟨List.replicate 20 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[36]? =
      some ⟨List.replicate 11 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[37]? =
      some ⟨List.replicate 10 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[38]? =
      some ⟨List.replicate 5 .i64, List.replicate 3 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms occurrence_behavior
#print axioms plan_behavior
#print axioms periodic_behavior
#print axioms series_calls
#print axioms event_behavior
#print axioms combine_behavior
#print axioms tallies_calls
#print axioms interface

/-- Every episode of canonical rows through the module: each occurrence, plan, and event call on
its row's words returns the row's results, each chain of periods follows `Chain.run` from the
initial state, each of the five folds of `combine` follows `tally` from 0, 0, 0, and the host
procedure, with these folds and the links of the specification, gives the episode's summary. -/
theorem episode_calls (env : HostEnv Unit) (store : Store Unit) (e : Episode) (now : UInt64)
    (ho : ∀ o ∈ e.occurrences, o.Canonical now) (hp : ∀ p ∈ e.plans, p.Canonical now)
    (hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now)
    (he : ∀ r ∈ e.events, r.review.Canonical now) :
    (∀ o ∈ e.occurrences,
        OccurrenceReturned compiled.module env store (o.words ++ [now]) (o.results now)) ∧
      (∀ p ∈ e.plans, PlanReturned compiled.module env store (p.words ++ [now]) (p.results now)) ∧
      (∀ kr ∈ e.periodic, ChainCalls compiled.module env store kr.1 now Chain.initial kr.2) ∧
      (∀ r ∈ e.events,
        EventReturned compiled.module env store (r.words ++ [now]) (r.results now)) ∧
      (∀ rows ∈ e.rows now, TallyCalls compiled.module env store (some Tally.initial) rows) ∧
      Cases.host e now = (e.summary now).map Cases.Kinds.bits := by
  refine ⟨fun o m => ?_, fun p m => ?_,
    fun kr m => series_calls env store kr.1 now Chain.initial kr.2 (hc kr m), fun r m => ?_,
    fun rows _ => tallies_calls env store rows, Cases.host_summary e now ho hp hc he⟩
  · have c := occurrence_call env store o.key o.facts.word o.action.deadline o.action.act.status
      o.action.act.time o.consistent.code o.assessment.cites o.assessment.word
      o.assessment.due.deadline o.assessment.due.act.status o.assessment.due.act.time
      o.assessment.submission.deadline o.assessment.submission.act.status
      o.assessment.submission.act.time now
    have r := occurrence_row o now (ho o m)
    unfold Occurrence.call at r
    rw [r] at c
    simpa [Occurrence.words] using c
  · have c := plan_call env store p.key p.decision.status p.decision.time p.decisionCites
      p.assessed.status p.assessed.time p.cites p.contents.word p.submission.deadline
      p.submission.act.status p.submission.act.time p.approval.status p.approval.time
      p.implementation.deadline p.implementation.act.status p.implementation.act.time
      p.manual.deadline p.manual.act.status p.manual.act.time now
    have r := plan_row p now (hp p m)
    unfold Plan.call at r
    rw [r] at c
    simpa [Plan.words] using c
  · have c := event_call env store r.key r.facts.word r.inForce.code r.review.cites r.review.word
      r.review.start r.review.due.deadline r.review.due.act.status r.review.due.act.time now
    have w := event_row r now (he r m)
    unfold EventReview.call at w
    rw [w] at c
    simpa [EventReview.words] using c

/-- Nonvacuous runs through the module's calls, each on the words of a canonical typed row: the
good observation of episode A on day 150, with every duty met; the ingestion of episode B on day
400, also met; plan B's bad order on day 500, with the implementation before the approval failed;
plan B's two periods on day 900, the first met and the second open; the review that followed
occurrence C, met on day 900; a fold whose second key repeats the first, which the composition
refuses; and malformed words of an occurrence, with a facts word of 18 bits, which no canonical
occurrence has. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Cases.occA.Canonical 150 ∧
      Cases.occA.words = [1, 92837, 10, 2, 10, 1, 1, 22369637, 100, 2, 80, 120, 2, 90] ∧
      OccurrenceReturned compiled.module env store
        [1, 92837, 10, 2, 10, 1, 1, 22369637, 100, 2, 80, 120, 2, 90, 150]
        (2473, 1, 1, 153391689, 1, 0, 0) ∧
      Cases.occA.results 150 = (2473, 1, 1, 153391689, 1, 0, 0) ∧
      Cases.occA.assessmentFinding 150 = .met ∧
      Cases.occB.Canonical 400 ∧
      OccurrenceReturned compiled.module env store (Cases.occB.words ++ [400])
        (1129, 1, 1, 153391689, 1, 0, 0) ∧
      Cases.occB.facts.ingested = .yes ∧
      Cases.planB'.Canonical 500 ∧
      Cases.planB'.words =
        [2, 2, 300, 2, 2, 270, 2, 1466015503701, 360, 2, 320, 2, 340, 400, 2, 335, 400, 2, 355] ∧
      PlanReturned compiled.module env store
        [2, 2, 300, 2, 2, 270, 2, 1466015503701, 360, 2, 320, 2, 340, 400, 2, 335, 400, 2, 355,
          500]
        (2, 1, 1, 4, 1, 1317624576693539401, 1) ∧
      Cases.planB'.implementationFinding 500 = .failed ∧
      (∀ r ∈ Cases.periodsB, r.Canonical 900) ∧
      ChainCalls compiled.module env store 2 900 Chain.initial Cases.periodsB ∧
      (Chain.initial.run 2 Cases.periodsB 900).seen = ⟨false, true, false, false, false⟩ ∧
      Cases.eventC.review.Canonical 900 ∧
      Cases.eventC.words = [3, 10837, 1, 3, 5, 800, 830, 2, 820] ∧
      EventReturned compiled.module env store [3, 10837, 1, 3, 5, 800, 830, 2, 820, 900]
        (1, 1, 9, 0) ∧
      Cases.eventC.finding 900 = .met ∧
      TallyCalls compiled.module env store (some Tally.initial)
        [(2, Cases.occB.assessmentSummary 400), (2, Cases.occB.assessmentSummary 400)] ∧
      tally [(2, Cases.occB.assessmentSummary 400), (2, Cases.occB.assessmentSummary 400)] =
        none ∧
      (¬ ∃ o : Occurrence, o.Canonical 150 ∧
        o.words = [1, 262144, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 2, 90]) ∧
      OccurrenceReturned compiled.module env store
        [1, 262144, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150] (0, 7, 7, 0, 7, 32, 32) := by
  have oc : Cases.occA.Canonical 150 :=
    ⟨fun t h => by cases h; decide, fun t h => by cases h; decide, fun t h => by cases h; decide⟩
  have bc : Cases.occB.Canonical 400 :=
    ⟨fun t h => by cases h; decide, fun t h => by cases h; decide, fun t h => by cases h; decide⟩
  have b1 := (episode_calls env store ⟨[Cases.occB], [], [], []⟩ 400
    (fun o m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m; exact bc)
    (fun p m => by cases m) (fun kr m => by cases m) (fun r m => by cases m)).1 Cases.occB
    (.head _)
  have v0 : Cases.occB.results 400 = (1129, 1, 1, 153391689, 1, 0, 0) := by decide +kernel
  rw [v0] at b1
  have nm : ¬ ∃ o : Occurrence, o.Canonical 150 ∧
      o.words = [1, 262144, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 2, 90] := by
    rintro ⟨o, -, hw⟩
    have hf : o.facts.word = 262144 := by
      simp only [Occurrence.words, List.cons.injEq] at hw
      exact hw.2.1
    exact absurd (facts_lt o.facts) (by rw [hf]; decide)
  have m1 := occurrence_call env store 1 262144 10 2 10 1 1 0 100 2 80 120 2 90 150
  rw [occurrence_malformed nm] at m1
  have pc : Cases.planB'.Canonical 500 :=
    ⟨fun t h => by rcases h with h | h <;> cases h; decide, fun t h => by cases h; decide,
      fun t h => by cases h; decide, fun t h => by cases h; decide,
      fun t h => by cases h; decide, fun t h => by cases h; decide⟩
  have rc : ∀ r ∈ Cases.periodsB, r.Canonical 900 := by
    intro r m
    simp only [Cases.periodsB, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨by decide, fun t h => by cases h; exact ⟨by decide, by decide⟩⟩
    · exact ⟨by decide, fun t h => by cases h⟩
  have ec : Cases.eventC.review.Canonical 900 :=
    ⟨by decide, fun t h => by cases h; exact ⟨by decide, by decide⟩⟩
  have o1 := occurrence_call env store 1 92837 10 2 10 1 1 22369637 100 2 80 120 2 90 150
  have p1 := plan_call env store 2 2 300 2 2 270 2 1466015503701 360 2 320 2 340 400 2 335 400 2
    355 500
  have e1 := event_call env store 3 10837 1 3 5 800 830 2 820 900
  have v1 : occurrence 1 92837 10 2 10 1 1 22369637 100 2 80 120 2 90 150 =
      (2473, 1, 1, 153391689, 1, 0, 0) := by decide +kernel
  have v2 : plan 2 2 300 2 2 270 2 1466015503701 360 2 320 2 340 400 2 335 400 2 355 500 =
      (2, 1, 1, 4, 1, 1317624576693539401, 1) := by decide +kernel
  have v3 : event 3 10837 1 3 5 800 830 2 820 900 = (1, 1, 9, 0) := by decide +kernel
  rw [v1] at o1
  rw [v2] at p1
  rw [v3] at e1
  exact ⟨oc, by decide +kernel, o1, by decide +kernel, by decide +kernel, bc, b1,
    by decide +kernel, pc, by decide +kernel,
    p1, by decide +kernel, rc, series_calls env store 2 900 Chain.initial Cases.periodsB rc,
    by decide +kernel, ec, by decide +kernel, e1, by decide +kernel, tallies_calls env store _,
    by decide +kernel, nm, m1⟩

#print axioms episode_calls
#print axioms nonvacuous_runs

end Demos.ATC.Wildlife
