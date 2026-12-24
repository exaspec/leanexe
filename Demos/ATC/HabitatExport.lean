module

public import Demos.ATC.HabitatVerified
public import Demos.ATC.HabitatCases
public import Demos.ATC.WildlifeExport
public import Verified.Call

@[expose] public section

/-! The exports of `atcHabitat.wasm`: `force` (function 6), `forceAt` (7), `seek` (8), `planLink`
(9), `claimPlan` (10), `eventLink` (11), `claimEvent` (12), `chainLink` (13), `claimChain` (14),
and `unite` (15), with the words of `Demos/ATC/Habitat.lean`.  Every call keeps the store and
returns its word function's results on every input, so `Behavior` carries
`Demos.ATC.Habitat.host` to the compiled calls: each call that the host makes to this module is an
instance of it, each fold of the host runs as `Folds` states, and each call to `atcWildlife.wasm`
is an instance of `Demos.ATC.Wildlife.episode_calls`.  On rows that are not canonical the host
returns no summary (`Demos.ATC.Habitat.host_rejects`).  The theorems carry no premise on the
host.  The trusted boundary is the caller's typed record, as `Demos/ATC/Habitat.lean` states. -/

namespace Demos.ATC.Habitat

open Wasm LeanExe.Pipeline

def habitatVals (ws : List UInt64) : List Value := ws.map Value.i64

/-- Every run of function `idx` on the words `ws` returns the words `outs` and keeps the store. -/
def Returns (mod : Wasm.Module) (idx : Nat) (env : HostEnv Unit) (store : Store Unit)
    (ws outs : List UInt64) : Prop :=
  Runs false env mod idx store (habitatVals ws).reverse fun final vs =>
    final = store ∧ vs = (habitatVals outs).reverse

def pairWords (p : UInt64 × UInt64) : List UInt64 := [p.1, p.2]

def searchWords (s : Search) : List UInt64 := [s.1, s.2.1, s.2.2.1, s.2.2.2]

theorem force_call (env : HostEnv Unit) (store : Store Unit) (det istatus itime : UInt64) :
    Returns compiled.module 6 env store [det, istatus, itime] (pairWords (force det istatus itime))
        := by
  have h := compiled.force.pure env store (det, istatus, itime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem forceAt_call (env : HostEnv Unit) (store : Store Unit) (acc fstatus ftime t : UInt64) :
    Returns compiled.module 7 env store [acc, fstatus, ftime, t] [forceAt acc fstatus ftime t] := by
  have h := compiled.forceAt.pure env store (acc, fstatus, ftime, t)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem seek_call (env : HostEnv Unit) (store : Store Unit) (found a b c key k x y z : UInt64) :
    Returns compiled.module 8 env store [found, a, b, c, key, k, x, y, z] (searchWords (seek found a
        b c key k x y z)) := by
  have h := compiled.seek.pure env store (found, a, b, c, key, k, x, y, z)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem planLink_call (env : HostEnv Unit) (store : Store Unit)
    (trig sstatus stime found astatus atime : UInt64) :
    Returns compiled.module 9 env store [trig, sstatus, stime, found, astatus, atime] [planLink trig
        sstatus stime found astatus atime] := by
  have h := compiled.planLink.pure env store (trig, sstatus, stime, found, astatus, atime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem claimPlan_call (env : HostEnv Unit) (store : Store Unit) (state pkey okey trig : UInt64) :
    Returns compiled.module 10 env store [state, pkey, okey, trig] [claimPlan state pkey okey trig]
        := by
  have h := compiled.claimPlan.pure env store (state, pkey, okey, trig)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem eventLink_call (env : HostEnv Unit) (store : Store Unit)
    (found ofacts otime now rfacts rstart rforce plans : UInt64) :
    Returns compiled.module 11 env store [found, ofacts, otime, now, rfacts, rstart, rforce, plans]
        [eventLink found ofacts otime now rfacts rstart rforce plans] := by
  have h := compiled.eventLink.pure env store (found, ofacts, otime, now, rfacts, rstart, rforce,
      plans)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem claimEvent_call (env : HostEnv Unit) (store : Store Unit) (state rkey okey : UInt64) :
    Returns compiled.module 12 env store [state, rkey, okey] [claimEvent state rkey okey] := by
  have h := compiled.claimEvent.pure env store (state, rkey, okey)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem chainLink_call (env : HostEnv Unit) (store : Store Unit)
    (fstatus ftime found first known : UInt64) :
    Returns compiled.module 13 env store [fstatus, ftime, found, first, known] [chainLink fstatus
        ftime found first known] := by
  have h := compiled.chainLink.pure env store (fstatus, ftime, found, first, known)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem claimChain_call (env : HostEnv Unit) (store : Store Unit)
    (state ckey pkey fstatus : UInt64) :
    Returns compiled.module 14 env store [state, ckey, pkey, fstatus] [claimChain state ckey pkey
        fstatus] := by
  have h := compiled.claimChain.pure env store (state, ckey, pkey, fstatus)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem unite_call (env : HostEnv Unit) (store : Store Unit) (acc s : UInt64) :
    Returns compiled.module 15 env store [acc, s] [unite acc s] := by
  have h := compiled.unite.pure env store (acc, s)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! The module. -/

/-- Every call of every export returns its word function's results. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ det istatus itime : UInt64, Returns mod 6 env store [det, istatus, itime] (pairWords (force
          det istatus itime))) ∧
    (∀ acc fstatus ftime t : UInt64, Returns mod 7 env store [acc, fstatus, ftime, t] [forceAt acc
          fstatus ftime t]) ∧
    (∀ found a b c key k x y z : UInt64, Returns mod 8 env store [found, a, b, c, key, k, x, y, z]
          (searchWords (seek found a b c key k x y z))) ∧
    (∀ trig sstatus stime found astatus atime : UInt64, Returns mod 9 env store [trig, sstatus,
          stime, found, astatus, atime] [planLink trig sstatus stime found astatus atime]) ∧
    (∀ state pkey okey trig : UInt64, Returns mod 10 env store [state, pkey, okey, trig] [claimPlan
          state pkey okey trig]) ∧
    (∀ found ofacts otime now rfacts rstart rforce plans : UInt64, Returns mod 11 env store [found,
          ofacts, otime, now, rfacts, rstart, rforce, plans] [eventLink found ofacts otime now
          rfacts rstart rforce plans]) ∧
    (∀ state rkey okey : UInt64, Returns mod 12 env store [state, rkey, okey] [claimEvent state rkey
          okey]) ∧
    (∀ fstatus ftime found first known : UInt64, Returns mod 13 env store [fstatus, ftime, found,
          first, known] [chainLink fstatus ftime found first known]) ∧
    (∀ state ckey pkey fstatus : UInt64, Returns mod 14 env store [state, ckey, pkey, fstatus]
          [claimChain state ckey pkey fstatus]) ∧
    (∀ acc s : UInt64, Returns mod 15 env store [acc, s] [unite acc s])

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨force_call env store, forceAt_call env store, seek_call env store, planLink_call env store,
    claimPlan_call env store, eventLink_call env store, claimEvent_call env store,
    chainLink_call env store, claimChain_call env store, unite_call env store⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "force", 6), (0, "forceAt", 7), (0, "seek", 8),
    (0, "planLink", 9), (0, "claimPlan", 10), (0, "eventLink", 11), (0, "claimEvent", 12),
    (0, "chainLink", 13), (0, "claimChain", 14), (0, "unite", 15), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "force" = some 6 ∧ mod.findExport "forceAt" = some 7 ∧
    mod.findExport "seek" = some 8 ∧ mod.findExport "planLink" = some 9 ∧
    mod.findExport "claimPlan" = some 10 ∧ mod.findExport "eventLink" = some 11 ∧
    mod.findExport "claimEvent" = some 12 ∧ mod.findExport "chainLink" = some 13 ∧
    mod.findExport "claimChain" = some 14 ∧ mod.findExport "unite" = some 15 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 3 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 9 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! The folds of the host procedure as runs. -/

/-- A host passes the search state that one call of `seek` returns to the next call, over rows of
a key and three words. -/
def SeekCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (key : UInt64) :
    Search → List (UInt64 × UInt64 × UInt64 × UInt64) → Prop
  | _, [] => True
  | s, (k, x, y, z) :: rows =>
    Returns mod 8 env store [s.1, s.2.1, s.2.2.1, s.2.2.2, key, k, x, y, z]
        (searchWords (seekStep key k x y z s)) ∧
      SeekCalls mod env store key (seekStep key k x y z s) rows

/-- A host passes the state of `claimPlan` to the next call, over occurrences' keys and trigger
words. -/
def ClaimPlanCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (pkey : UInt64) :
    UInt64 → List (UInt64 × UInt64) → Prop
  | _, [] => True
  | st, (okey, trig) :: rows =>
    Returns mod 10 env store [st, pkey, okey, trig] [claimPlan st pkey okey trig] ∧
      ClaimPlanCalls mod env store pkey (claimPlan st pkey okey trig) rows

/-- A host passes the state of `claimEvent` to the next call, over occurrences' keys. -/
def ClaimEventCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (rkey : UInt64) :
    UInt64 → List UInt64 → Prop
  | _, [] => True
  | st, okey :: rows =>
    Returns mod 12 env store [st, rkey, okey] [claimEvent st rkey okey] ∧
      ClaimEventCalls mod env store rkey (claimEvent st rkey okey) rows

/-- A host passes the state of `claimChain` to the next call, over plans' keys and force
statuses. -/
def ClaimChainCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (ckey : UInt64) :
    UInt64 → List (UInt64 × UInt64) → Prop
  | _, [] => True
  | st, (pkey, fstatus) :: rows =>
    Returns mod 14 env store [st, ckey, pkey, fstatus] [claimChain st ckey pkey fstatus] ∧
      ClaimChainCalls mod env store ckey (claimChain st ckey pkey fstatus) rows

/-- A host passes the evidence that `forceAt` returns to the next call, over the plans' forces at
the time `t`; `plansAt` folds the plan rows from the last one, from 2. -/
def ForceAtCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (t : UInt64) :
    UInt64 → List (UInt64 × UInt64) → Prop
  | _, [] => True
  | acc, (fstatus, ftime) :: rows =>
    Returns mod 7 env store [acc, fstatus, ftime, t] [forceAt acc fstatus ftime t] ∧
      ForceAtCalls mod env store t (forceAt acc fstatus ftime t) rows

/-- A host passes the union that `unite` returns to the next call, from 0. -/
def UniteCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    UInt64 → List UInt64 → Prop
  | _, [] => True
  | acc, s :: rows =>
    Returns mod 15 env store [acc, s] [unite acc s] ∧ UniteCalls mod env store (unite acc s) rows

/-- Every fold of the host procedure from every state over every list of rows. -/
def Folds (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ key s rows, SeekCalls mod env store key s rows) ∧
    (∀ pkey st rows, ClaimPlanCalls mod env store pkey st rows) ∧
    (∀ rkey st rows, ClaimEventCalls mod env store rkey st rows) ∧
    (∀ ckey st rows, ClaimChainCalls mod env store ckey st rows) ∧
    (∀ t acc rows, ForceAtCalls mod env store t acc rows) ∧
    (∀ acc rows, UniteCalls mod env store acc rows)

theorem folds : Folds compiled.module := by
  intro env store
  refine ⟨fun key s rows => ?_, fun pkey st rows => ?_, fun rkey st rows => ?_,
    fun ckey st rows => ?_, fun t acc rows => ?_, fun acc rows => ?_⟩
  · induction rows generalizing s with
    | nil => trivial
    | cons r rows ih =>
      obtain ⟨k, x, y, z⟩ := r
      exact ⟨seek_call env store s.1 s.2.1 s.2.2.1 s.2.2.2 key k x y z, ih _⟩
  · induction rows generalizing st with
    | nil => trivial
    | cons r rows ih =>
      obtain ⟨okey, trig⟩ := r
      exact ⟨claimPlan_call env store st pkey okey trig, ih _⟩
  · induction rows generalizing st with
    | nil => trivial
    | cons okey rows ih => exact ⟨claimEvent_call env store st rkey okey, ih _⟩
  · induction rows generalizing st with
    | nil => trivial
    | cons r rows ih =>
      obtain ⟨pkey, fstatus⟩ := r
      exact ⟨claimChain_call env store st ckey pkey fstatus, ih _⟩
  · induction rows generalizing acc with
    | nil => trivial
    | cons r rows ih =>
      obtain ⟨fstatus, ftime⟩ := r
      exact ⟨forceAt_call env store acc fstatus ftime t, ih _⟩
  · induction rows generalizing acc with
    | nil => trivial
    | cons s rows ih => exact ⟨unite_call env store acc s, ih _⟩

/-! Episodes through both modules. -/

/-- Every episode of canonical rows, of any length, through `atcWildlife.wasm` and
`atcHabitat.wasm`: the row calls, the chains, and the folds of the old module return the rows'
results (`Demos.ATC.Wildlife.episode_calls`), every call of this module returns its word
function's results, the host's link words are the words of the specification's links, and the
host gives the words of `Episode.summary`. -/
theorem episode_summary (env : HostEnv Unit) (store : Store Unit) (e : Wildlife.Episode)
    (now : UInt64) (ho : ∀ o ∈ e.occurrences, o.Canonical now)
    (hp : ∀ p ∈ e.plans, p.Canonical now) (hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now)
    (he : ∀ r ∈ e.events, r.review.Canonical now) :
    (∀ o ∈ e.occurrences, Wildlife.OccurrenceReturned Wildlife.compiled.module env store
        (o.words ++ [now]) (o.results now)) ∧
      (∀ p ∈ e.plans, Wildlife.PlanReturned Wildlife.compiled.module env store
        (p.words ++ [now]) (p.results now)) ∧
      (∀ kr ∈ e.periodic, Wildlife.ChainCalls Wildlife.compiled.module env store kr.1 now
        Wildlife.Chain.initial kr.2) ∧
      (∀ r ∈ e.events, Wildlife.EventReturned Wildlife.compiled.module env store
        (r.words ++ [now]) (r.results now)) ∧
      (∀ rows ∈ e.rows now, Wildlife.TallyCalls Wildlife.compiled.module env store
        (some Wildlife.Tally.initial) rows) ∧
      Behavior compiled.module ∧ Folds compiled.module ∧
      planLinkWord e now = e.planLinks.bits ∧ eventLinkWord e now = (e.eventLinks now).bits ∧
      chainLinkWord e now = e.chainLinks.bits ∧
      host e now = (e.summary now).map Wildlife.Cases.Kinds.bits := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := Wildlife.episode_calls env store e now ho hp hc he
  exact ⟨c1, c2, c3, c4, c5, behavior, folds, planLinkWord_eq e now ho, eventLinkWord_eq e now hp,
    chainLinkWord_eq e now hp hc, host_summary e now ho hp hc he⟩

/-- Nonvacuous runs through the module on the words of episode B and its variants of
`Demos/ATC/HabitatCases.lean`: plan B's force from its determination word 2 and implementation on
day 350; the search of the plan rows for occurrence B; occurrence B's plan link, which holds, and
the same link when the occurrence's submission is outstanding, which is inconsistent; the event
link of occurrence C on day 340, whose row claims a plan in force before the implementation; the
chain link of a chain that starts on day 1000; the reverse link of a chain for a plan never in
force; and malformed words: a determination word of 7, which `plan` returns for malformed words,
and a search state of 2. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Returns compiled.module 6 env store [2, 2, 350] [2, 350] ∧
    Returns compiled.module 8 env store [0, 0, 0, 0, 2, 2, 2, 270, 0] [1, 2, 270, 0] ∧
    Returns compiled.module 9 env store [1129, 2, 270, 1, 2, 270] [0] ∧
    Returns compiled.module 9 env store [1129, 1, 0, 1, 2, 270] [16] ∧
    Returns compiled.module 11 env store [1, 10837, 340, 900, 10837, 340, 1, 2] [16] ∧
    Returns compiled.module 13 env store [2, 350, 1, 1000, 2] [16] ∧
    Returns compiled.module 14 env store [16, 3, 3, 1] [16] ∧
    Returns compiled.module 6 env store [7, 2, 350] [4, 0] ∧
    Returns compiled.module 9 env store [1129, 2, 270, 2, 0, 0] [32] := by
  have r1 := force_call env store 2 2 350
  have r2 := seek_call env store 0 0 0 0 2 2 2 270 0
  have r3 := planLink_call env store 1129 2 270 1 2 270
  have r4 := planLink_call env store 1129 1 0 1 2 270
  have r5 := eventLink_call env store 1 10837 340 900 10837 340 1 2
  have r6 := chainLink_call env store 2 350 1 1000 2
  have r7 := claimChain_call env store 16 3 3 1
  have r8 := force_call env store 7 2 350
  have r9 := planLink_call env store 1129 2 270 2 0 0
  have v1 : pairWords (force 2 2 350) = [2, 350] := by decide +kernel
  have v2 : searchWords (seek 0 0 0 0 2 2 2 270 0) = [1, 2, 270, 0] := by decide +kernel
  have v3 : planLink 1129 2 270 1 2 270 = 0 := by decide +kernel
  have v4 : planLink 1129 1 0 1 2 270 = 16 := by decide +kernel
  have v5 : eventLink 1 10837 340 900 10837 340 1 2 = 16 := by decide +kernel
  have v6 : chainLink 2 350 1 1000 2 = 16 := by decide +kernel
  have v7 : claimChain 16 3 3 1 = 16 := by decide +kernel
  have v8 : pairWords (force 7 2 350) = [4, 0] := by decide +kernel
  have v9 : planLink 1129 2 270 2 0 0 = 32 := by decide +kernel
  rw [v1] at r1
  rw [v2] at r2
  rw [v3] at r3
  rw [v4] at r4
  rw [v5] at r5
  rw [v6] at r6
  rw [v7] at r7
  rw [v8] at r8
  rw [v9] at r9
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩

#print axioms behavior
#print axioms folds
#print axioms interface
#print axioms episode_summary
#print axioms nonvacuous_runs

end Demos.ATC.Habitat
