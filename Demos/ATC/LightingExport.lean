module

public import Demos.ATC.LightingVerified
public import Verified.Call
public import Demos.ATC.LightingProof

@[expose] public section

namespace Demos.ATC.Lighting

open Wasm LeanExe.Pipeline


def emergencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (known action : UInt64),
    let out := emergency known action
    Runs false env mod 2 store
      ([known, action].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem emergency_call : emergencyCall compiled.module := by
  intro env store known action
  have h := compiled.emergency.pure env store (known, action)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def missingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (start eta finish fuel found located uninterrupted : UInt64),
    let out := missing start eta finish fuel found located uninterrupted
    Runs false env mod 3 store
      ([start, eta, finish, fuel, found, located, uninterrupted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem missing_call : missingCall compiled.module := by
  intro env store start eta finish fuel found located uninterrupted
  have h := compiled.missing.pure env store (start, eta, finish, fuel, found, located, uninterrupted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def reilCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lit landed leftPattern finished operating : UInt64),
    let out := reil lit landed leftPattern finished operating
    Runs false env mod 4 store
      ([lit, landed, leftPattern, finished, operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reil_call : reilCall compiled.module := by
  intro env store lit landed leftPattern finished operating
  have h := compiled.reil.pure env store (lit, landed, leftPattern, finished, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def slopeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (inUse operating : UInt64),
    let out := slope inUse operating
    Runs false env mod 5 store
      ([inUse, operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem slope_call : slopeCall compiled.module := by
  intro env store inUse operating
  have h := compiled.slope.pure env store (inUse, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def approachCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night landing toServed approachMade ceiling vis requested judged contrary operating : UInt64),
    let out := approach night landing toServed approachMade ceiling vis requested judged contrary operating
    Runs false env mod 6 store
      ([night, landing, toServed, approachMade, ceiling, vis, requested, judged, contrary,
      operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem approach_call : approachCall compiled.module := by
  intro env store night landing toServed approachMade ceiling vis requested judged contrary operating
  have h := compiled.approach.pure env store (night, landing, toServed, approachMade, ceiling,
      vis, requested, judged, contrary, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def flashCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (vis instrument requested judged contrary approachOn operating : UInt64),
    let out := flash vis instrument requested judged contrary approachOn operating
    Runs false env mod 7 store
      ([vis, instrument, requested, judged, contrary, approachOn,
      operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem flash_call : flashCall compiled.module := by
  intro env store vis instrument requested judged contrary approachOn operating
  have h := compiled.flash.pure env store (vis, instrument, requested, judged, contrary,
      approachOn, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def changeoverCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (vis hasRvr rvr requested judged contrary alsf ssalr : UInt64),
    let out := changeover vis hasRvr rvr requested judged contrary alsf ssalr
    Runs false env mod 8 store
      ([vis, hasRvr, rvr, requested, judged, contrary, alsf, ssalr].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem changeover_call : changeoverCall compiled.module := by
  intro env store vis hasRvr rvr requested judged contrary alsf ssalr
  have h := compiled.changeover.pure env store (vis, hasRvr, rvr, requested, judged, contrary, alsf, ssalr)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def edgeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis due ended operating : UInt64),
    let out := edge night vis due ended operating
    Runs false env mod 9 store
      ([night, vis, due, ended, operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem edge_call : edgeCall compiled.module := by
  intro env store night vis due ended operating
  have h := compiled.edge.pure env store (night, vis, due, ended, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def closureCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (notam flight unaffected : UInt64),
    let out := closure notam flight unaffected
    Runs false env mod 10 store
      ([notam, flight, unaffected].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem closure_call : closureCall compiled.module := by
  intro env store notam flight unaffected
  have h := compiled.closure.pure env store (notam, flight, unaffected)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def edgeChangeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (directive necessary requested adverse : UInt64),
    let out := edgeChange directive necessary requested adverse
    Runs false env mod 11 store
      ([directive, necessary, requested, adverse].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem edgeChange_call : edgeChangeCall compiled.module := by
  intro env store directive necessary requested adverse
  have h := compiled.edgeChange.pure env store (directive, necessary, requested, adverse)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def informCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (possible told advance : UInt64),
    let out := inform possible told advance
    Runs false env mod 12 store
      ([possible, told, advance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inform_call : informCall compiled.module := by
  intro env store possible told advance
  have h := compiled.inform.pure env store (possible, told, advance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def turnoffCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (arrival taxiway beyond directive requested operating : UInt64),
    let out := turnoff arrival taxiway beyond directive requested operating
    Runs false env mod 13 store
      ([arrival, taxiway, beyond, directive, requested, operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem turnoff_call : turnoffCall compiled.module := by
  intro env store arrival taxiway beyond directive requested operating
  have h := compiled.turnoff.pure env store (arrival, taxiway, beyond, directive, requested, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def fixedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (beacon night below operating : UInt64),
    let out := fixed beacon night below operating
    Runs false env mod 14 store
      ([beacon, night, below, operating].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem fixed_call : fixedCall compiled.module := by
  intro env store beacon night below operating
  have h := compiled.fixed.pure env store (beacon, night, below, operating)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "emergency", 2), (0, "missing", 3), (0, "reil", 4),
      (0, "slope", 5), (0, "approach", 6), (0, "flash", 7), (0, "changeover", 8), (0, "edge", 9),
      (0, "closure", 10), (0, "edgeChange", 11), (0, "inform", 12), (0, "turnoff", 13),
      (0, "fixed", 14),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "emergency" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "missing" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reil" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "slope" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "approach" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 10 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "flash" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "changeover" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "edge" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "closure" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "edgeChange" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inform" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "turnoff" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "fixed" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    emergencyCall mod ∧ missingCall mod ∧ reilCall mod ∧ slopeCall mod ∧ approachCall mod ∧
      flashCall mod ∧ changeoverCall mod ∧ edgeCall mod ∧ closureCall mod ∧ edgeChangeCall mod ∧
      informCall mod ∧ turnoffCall mod ∧ fixedCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, emergency_call, missing_call, reil_call, slope_call, approach_call,
      flash_call, changeover_call, edge_call, closure_call, edgeChange_call, inform_call,
      turnoff_call, fixed_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (known action : UInt64),
      Runs false env m 2 store
        ([known, action].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (known ≤ 1 ∧ action ≤ 1)
      (Emergency (known = 1) (action = 1)) r)) ∧
    (∀ (start eta finish fuel found located uninterrupted : UInt64),
      Runs false env m 3 store
        ([start, eta, finish, fuel, found, located, uninterrupted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (found ≤ 1 ∧ uninterrupted ≤ 1)
      (Missing start.toNat eta.toNat finish.toNat fuel.toNat (found = 1) located.toNat
              (uninterrupted = 1)) r)) ∧
    (∀ (lit landed leftPattern finished operating : UInt64),
      Runs false env m 4 store
        ([lit, landed, leftPattern, finished, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (lit ≤ 1 ∧ landed ≤ 1 ∧ leftPattern ≤ 1 ∧ finished ≤ 1 ∧ operating ≤ 1)
      (Reil (lit = 1) (landed = 1) (leftPattern = 1) (finished = 1) (operating = 1)) r)) ∧
    (∀ (inUse operating : UInt64),
      Runs false env m 5 store
        ([inUse, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (inUse ≤ 1 ∧ operating ≤ 1)
      (Slope (inUse = 1) (operating = 1)) r)) ∧
    (∀ (night landing toServed approachMade ceiling vis requested judged contrary operating : UInt64),
      Runs false env m 6 store
        ([night, landing, toServed, approachMade, ceiling, vis, requested, judged, contrary,
      operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ landing ≤ 1 ∧ toServed ≤ 1 ∧ approachMade ≤ 1 ∧ requested ≤ 1 ∧
              judged ≤ 1 ∧ contrary ≤ 1 ∧ operating ≤ 1)
      (Approach (night = 1) (landing = 1) (toServed = 1) (approachMade = 1) ceiling.toNat
              vis.toNat (requested = 1) (judged = 1) (contrary = 1) (operating = 1)) r)) ∧
    (∀ (vis instrument requested judged contrary approachOn operating : UInt64),
      Runs false env m 7 store
        ([vis, instrument, requested, judged, contrary, approachOn, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (instrument ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ approachOn ≤ 1 ∧
              operating ≤ 1)
      (Flash vis.toNat (instrument = 1) (requested = 1) (judged = 1) (contrary = 1) (approachOn
              = 1) (operating = 1)) r)) ∧
    (∀ (vis hasRvr rvr requested judged contrary alsf ssalr : UInt64),
      Runs false env m 8 store
        ([vis, hasRvr, rvr, requested, judged, contrary, alsf, ssalr].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (hasRvr ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ alsf ≤ 1 ∧ ssalr ≤ 1)
      (Changeover vis.toNat (hasRvr = 1) rvr.toNat (requested = 1) (judged = 1) (contrary = 1)
              (alsf = 1) (ssalr = 1)) r)) ∧
    (∀ (night vis due ended operating : UInt64),
      Runs false env m 9 store
        ([night, vis, due, ended, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ due ≤ 1 ∧ ended ≤ 1 ∧ operating ≤ 1)
      (Edge (night = 1) vis.toNat (due = 1) (ended = 1) (operating = 1)) r)) ∧
    (∀ (notam flight unaffected : UInt64),
      Runs false env m 10 store
        ([notam, flight, unaffected].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (notam ≤ 1 ∧ flight ≤ 1 ∧ unaffected ≤ 1)
      (Closure (notam = 1) (flight = 1) (unaffected = 1)) r)) ∧
    (∀ (directive necessary requested adverse : UInt64),
      Runs false env m 11 store
        ([directive, necessary, requested, adverse].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (directive ≤ 1 ∧ necessary ≤ 1 ∧ requested ≤ 1 ∧ adverse ≤ 1)
      (EdgeChange (directive = 1) (necessary = 1) (requested = 1) (adverse = 1)) r)) ∧
    (∀ (possible told advance : UInt64),
      Runs false env m 12 store
        ([possible, told, advance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (possible ≤ 1 ∧ told ≤ 1 ∧ advance ≤ 1)
      (Inform (possible = 1) (told = 1) (advance = 1)) r)) ∧
    (∀ (arrival taxiway beyond directive requested operating : UInt64),
      Runs false env m 13 store
        ([arrival, taxiway, beyond, directive, requested, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (arrival ≤ 1 ∧ taxiway ≤ 1 ∧ beyond ≤ 1 ∧ directive ≤ 1 ∧ requested ≤ 1 ∧
              operating ≤ 1)
      (Turnoff (arrival = 1) (taxiway = 1) (beyond = 1) (directive = 1) (requested = 1)
              (operating = 1)) r)) ∧
    (∀ (beacon night below operating : UInt64),
      Runs false env m 14 store
        ([beacon, night, below, operating].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (beacon ≤ 1 ∧ night ≤ 1 ∧ below ≤ 1 ∧ operating ≤ 1)
      (Fixed (beacon = 1) (night = 1) (below = 1) (operating = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro known action
    exact (emergency_call env store known action).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, emergency known action, hv,
        emergency_exact known action⟩
  · intro start eta finish fuel found located uninterrupted
    exact (missing_call env store start eta finish fuel found located uninterrupted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, missing start eta finish fuel found located uninterrupted, hv,
        missing_exact start eta finish fuel found located uninterrupted⟩
  · intro lit landed leftPattern finished operating
    exact (reil_call env store lit landed leftPattern finished operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reil lit landed leftPattern finished operating, hv,
        reil_exact lit landed leftPattern finished operating⟩
  · intro inUse operating
    exact (slope_call env store inUse operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, slope inUse operating, hv,
        slope_exact inUse operating⟩
  · intro night landing toServed approachMade ceiling vis requested judged contrary operating
    exact (approach_call env store night landing toServed approachMade ceiling vis requested judged contrary operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      approach night landing toServed approachMade ceiling vis requested judged contrary operating,
      hv,
        approach_exact night landing toServed approachMade ceiling vis requested judged contrary operating⟩
  · intro vis instrument requested judged contrary approachOn operating
    exact (flash_call env store vis instrument requested judged contrary approachOn operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, flash vis instrument requested judged contrary approachOn operating, hv,
        flash_exact vis instrument requested judged contrary approachOn operating⟩
  · intro vis hasRvr rvr requested judged contrary alsf ssalr
    exact (changeover_call env store vis hasRvr rvr requested judged contrary alsf ssalr).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, changeover vis hasRvr rvr requested judged contrary alsf ssalr, hv,
        changeover_exact vis hasRvr rvr requested judged contrary alsf ssalr⟩
  · intro night vis due ended operating
    exact (edge_call env store night vis due ended operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, edge night vis due ended operating, hv,
        edge_exact night vis due ended operating⟩
  · intro notam flight unaffected
    exact (closure_call env store notam flight unaffected).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, closure notam flight unaffected, hv,
        closure_exact notam flight unaffected⟩
  · intro directive necessary requested adverse
    exact (edgeChange_call env store directive necessary requested adverse).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, edgeChange directive necessary requested adverse, hv,
        edgeChange_exact directive necessary requested adverse⟩
  · intro possible told advance
    exact (inform_call env store possible told advance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inform possible told advance, hv,
        inform_exact possible told advance⟩
  · intro arrival taxiway beyond directive requested operating
    exact (turnoff_call env store arrival taxiway beyond directive requested operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, turnoff arrival taxiway beyond directive requested operating, hv,
        turnoff_exact arrival taxiway beyond directive requested operating⟩
  · intro beacon night below operating
    exact (fixed_call env store beacon night below operating).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, fixed beacon night below operating, hv,
        fixed_exact beacon night below operating⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Lighting
