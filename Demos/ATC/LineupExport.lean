module

public import Demos.ATC.LineupVerified
public import Verified.Call
public import Demos.ATC.LineupProof

@[expose] public section

namespace Demos.ATC.Lineup

open Wasm LeanExe.Pipeline


def coexistCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (conflict full ceiling visibility : UInt64),
    let out := coexist conflict full ceiling visibility
    Runs false env mod 2 store
      ([conflict, full, ceiling, visibility].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem coexist_call : coexistCall compiled.module := by
  intro env store conflict full ceiling visibility
  have h := compiled.coexist.pure env store (conflict, full, ceiling, visibility)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pointCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (intersection visible verified departures : UInt64),
    let out := point intersection visible verified departures
    Runs false env mod 3 store
      ([intersection, visible, verified, departures].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem point_call : pointCall compiled.module := by
  intro env store intersection visible verified departures
  have h := compiled.point.pure env store (intersection, visible, verified, departures)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def afterDarkCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night intersection approved directive departures sole : UInt64),
    let out := afterDark night intersection approved directive departures sole
    Runs false env mod 4 store
      ([night, intersection, approved, directive, departures, sole].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem afterDark_call : afterDarkCall compiled.module := by
  intro env store night intersection approved directive departures sole
  have h := compiled.afterDark.pure env store (night, intersection, approved, directive, departures, sole)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def concurrentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (day another staffed : UInt64),
    let out := concurrent day another staffed
    Runs false env mod 5 store
      ([day, another, staffed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem concurrent_call : concurrentCall compiled.module := by
  intro env store day another staffed
  have h := compiled.concurrent.pure env store (day, another, staffed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def intersectCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (navy across : UInt64),
    let out := intersect navy across
    Runs false env mod 6 store
      ([navy, across].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem intersect_call : intersectCall compiled.module := by
  intro env store navy across
  have h := compiled.intersect.pure env store (navy, across)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (issued landed takingOff visible : UInt64),
    let out := traffic issued landed takingOff visible
    Runs false env mod 7 store
      ([issued, landed, takingOff, visible].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem traffic_call : trafficCall compiled.module := by
  intro env store issued landed takingOff visible
  have h := compiled.traffic.pure env store (issued, landed, takingOff, visible)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def closestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (present flying departingInformed : UInt64),
    let out := closest present flying departingInformed
    Runs false env mod 8 store
      ([present, flying, departingInformed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem closest_call : closestCall compiled.module := by
  intro env store present flying departingInformed
  have h := compiled.closest.pure env store (present, flying, departingInformed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def adviseArrivalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (present lineup informed : UInt64),
    let out := adviseArrival present lineup informed
    Runs false env mod 9 store
      ([present, lineup, informed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem adviseArrival_call : adviseArrivalCall compiled.module := by
  intro env store present lineup informed
  have h := compiled.adviseArrival.pure env store (present, lineup, informed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def amendCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (position delivery holdShort holdPosition : UInt64),
    let out := amend position delivery holdShort holdPosition
    Runs false env mod 10 store
      ([position, delivery, holdShort, holdPosition].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem amend_call : amendCall compiled.module := by
  intro env store position delivery holdShort holdPosition
  have h := compiled.amend.pure env store (position, delivery, holdShort, holdPosition)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def additionalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (inPosition military cleared continueHold taxiOff : UInt64),
    let out := additional inPosition military cleared continueHold taxiOff
    Runs false env mod 11 store
      ([inPosition, military, cleared, continueHold, taxiOff].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem additional_call : additionalCall compiled.module := by
  intro env store inPosition military cleared continueHold taxiOff
  have h := compiled.additional.pure env store (inPosition, military, cleared, continueHold, taxiOff)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def locationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (intersection mixed intersectionNamed endNamed : UInt64),
    let out := location intersection mixed intersectionNamed endNamed
    Runs false env mod 12 store
      ([intersection, mixed, intersectionNamed, endNamed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem location_call : locationCall compiled.module := by
  intro env store intersection mixed intersectionNamed endNamed
  have h := compiled.location.pure env store (intersection, mixed, intersectionNamed, endNamed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lengthWordsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (temporary permanent published fullLength shortenedAfter : UInt64),
    let out := lengthWords temporary permanent published fullLength shortenedAfter
    Runs false env mod 13 store
      ([temporary, permanent, published, fullLength, shortenedAfter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lengthWords_call : lengthWordsCall compiled.module := by
  intro env store temporary permanent published fullLength shortenedAfter
  have h := compiled.lengthWords.pure env store (temporary, permanent, published, fullLength, shortenedAfter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def priorCrossingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (complete noRoom noMarks cannotFinish named : UInt64),
    let out := priorCrossing complete noRoom noMarks cannotFinish named
    Runs false env mod 14 store
      ([complete, noRoom, noMarks, cannotFinish, named].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem priorCrossing_call : priorCrossingCall compiled.module := by
  intro env store complete noRoom noMarks cannotFinish named
  have h := compiled.priorCrossing.pure env store (complete, noRoom, noMarks, cannotFinish, named)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def delayCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (age additional : UInt64),
    let out := delay age additional
    Runs false env mod 15 store
      ([age, additional].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem delay_call : delayCall compiled.module := by
  intro env store age additional
  have h := compiled.delay.pure env store (age, additional)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def rollingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (heavy impliesRolling ashException : UInt64),
    let out := rolling heavy impliesRolling ashException
    Runs false env mod 16 store
      ([heavy, impliesRolling, ashException].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem rolling_call : rollingCall compiled.module := by
  intro env store heavy impliesRolling ashException
  have h := compiled.rolling.pure env store (heavy, impliesRolling, ashException)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def holdForWakeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (small same heavy delayForWake : UInt64),
    let out := holdForWake small same heavy delayForWake
    Runs false env mod 17 store
      ([small, same, heavy, delayForWake].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem holdForWake_call : holdForWakeCall compiled.module := by
  intro env store small same heavy delayForWake
  have h := compiled.holdForWake.pure env store (small, same, heavy, delayForWake)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "coexist", 2), (0, "point", 3), (0, "afterDark", 4), (0, "concurrent", 5), (0, "intersect", 6), (0, "traffic", 7), (0, "closest", 8), (0, "adviseArrival", 9), (0, "amend", 10), (0, "additional", 11), (0, "location", 12), (0, "lengthWords", 13), (0, "priorCrossing", 14), (0, "delay", 15), (0, "rolling", 16), (0, "holdForWake", 17),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "coexist" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "point" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "afterDark" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "concurrent" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "intersect" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "traffic" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "closest" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "adviseArrival" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "amend" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "additional" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "location" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lengthWords" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "priorCrossing" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "delay" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "rolling" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "holdForWake" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    coexistCall mod ∧ pointCall mod ∧ afterDarkCall mod ∧ concurrentCall mod ∧ intersectCall mod ∧ trafficCall mod ∧ closestCall mod ∧ adviseArrivalCall mod ∧ amendCall mod ∧ additionalCall mod ∧ locationCall mod ∧ lengthWordsCall mod ∧ priorCrossingCall mod ∧ delayCall mod ∧ rollingCall mod ∧ holdForWakeCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, coexist_call, point_call, afterDark_call, concurrent_call, intersect_call, traffic_call, closest_call, adviseArrival_call, amend_call, additional_call, location_call, lengthWords_call, priorCrossing_call, delay_call, rolling_call, holdForWake_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (conflict full ceiling visibility : UInt64),
      Runs false env m 2 store
        ([conflict, full, ceiling, visibility].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (conflict ≤ 1 ∧ full ≤ 1)
      (Coexist (conflict = 1) (full = 1) ceiling.toNat visibility.toNat) r)) ∧
    (∀ (intersection visible verified departures : UInt64),
      Runs false env m 3 store
        ([intersection, visible, verified, departures].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (intersection ≤ 1 ∧ visible ≤ 1 ∧ verified ≤ 1 ∧ departures ≤ 1)
      (Point (intersection = 1) (visible = 1) (verified = 1) (departures = 1)) r)) ∧
    (∀ (night intersection approved directive departures sole : UInt64),
      Runs false env m 4 store
        ([night, intersection, approved, directive, departures, sole].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ intersection ≤ 1 ∧ approved ≤ 1 ∧ directive ≤ 1 ∧ departures ≤ 1 ∧
              sole ≤ 1)
      (AfterDark (night = 1) (intersection = 1) (approved = 1) (directive = 1) (departures = 1)
              (sole = 1)) r)) ∧
    (∀ (day another staffed : UInt64),
      Runs false env m 5 store
        ([day, another, staffed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (day ≤ 1 ∧ another ≤ 1 ∧ staffed ≤ 1)
      (Concurrent (day = 1) (another = 1) (staffed = 1)) r)) ∧
    (∀ (navy across : UInt64),
      Runs false env m 6 store
        ([navy, across].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (navy ≤ 1 ∧ across ≤ 1)
      (Intersect (navy = 1) (across = 1)) r)) ∧
    (∀ (issued landed takingOff visible : UInt64),
      Runs false env m 7 store
        ([issued, landed, takingOff, visible].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (issued ≤ 1 ∧ landed ≤ 1 ∧ takingOff ≤ 1 ∧ visible ≤ 1)
      (Traffic (issued = 1) (landed = 1) (takingOff = 1) (visible = 1)) r)) ∧
    (∀ (present flying departingInformed : UInt64),
      Runs false env m 8 store
        ([present, flying, departingInformed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (present ≤ 1 ∧ departingInformed ≤ 1)
      (Closest (present = 1) flying.toNat (departingInformed = 1)) r)) ∧
    (∀ (present lineup informed : UInt64),
      Runs false env m 9 store
        ([present, lineup, informed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (present ≤ 1 ∧ lineup ≤ 1 ∧ informed ≤ 1)
      (AdviseArrival (present = 1) (lineup = 1) (informed = 1)) r)) ∧
    (∀ (position delivery holdShort holdPosition : UInt64),
      Runs false env m 10 store
        ([position, delivery, holdShort, holdPosition].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (position ≤ 2 ∧ delivery ≤ 1 ∧ holdShort ≤ 1 ∧ holdPosition ≤ 1)
      (Amend position.toNat (delivery = 1) (holdShort = 1) (holdPosition = 1)) r)) ∧
    (∀ (inPosition military cleared continueHold taxiOff : UInt64),
      Runs false env m 11 store
        ([inPosition, military, cleared, continueHold, taxiOff].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (inPosition ≤ 1 ∧ military ≤ 1 ∧ cleared ≤ 1 ∧ continueHold ≤ 1 ∧ taxiOff ≤ 1)
      (Additional (inPosition = 1) (military = 1) (cleared = 1) (continueHold = 1) (taxiOff =
              1)) r)) ∧
    (∀ (intersection mixed intersectionNamed endNamed : UInt64),
      Runs false env m 12 store
        ([intersection, mixed, intersectionNamed, endNamed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (intersection ≤ 1 ∧ mixed ≤ 1 ∧ intersectionNamed ≤ 1 ∧ endNamed ≤ 1)
      (Location (intersection = 1) (mixed = 1) (intersectionNamed = 1) (endNamed = 1)) r)) ∧
    (∀ (temporary permanent published fullLength shortenedAfter : UInt64),
      Runs false env m 13 store
        ([temporary, permanent, published, fullLength, shortenedAfter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ fullLength ≤ 1 ∧
              shortenedAfter ≤ 1)
      (LengthWords (temporary = 1) (permanent = 1) (published = 1) (fullLength = 1)
              (shortenedAfter = 1)) r)) ∧
    (∀ (complete noRoom noMarks cannotFinish named : UInt64),
      Runs false env m 14 store
        ([complete, noRoom, noMarks, cannotFinish, named].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (complete ≤ 1 ∧ noRoom ≤ 1 ∧ noMarks ≤ 1 ∧ cannotFinish ≤ 1 ∧ named ≤ 1)
      (PriorCrossing (complete = 1) (noRoom = 1) (noMarks = 1) (cannotFinish = 1) (named = 1)) r)) ∧
    (∀ (age additional : UInt64),
      Runs false env m 15 store
        ([age, additional].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (additional ≤ 1)
      (Delay age.toNat (additional = 1)) r)) ∧
    (∀ (heavy impliesRolling ashException : UInt64),
      Runs false env m 16 store
        ([heavy, impliesRolling, ashException].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (heavy ≤ 1 ∧ impliesRolling ≤ 1 ∧ ashException ≤ 1)
      (Rolling (heavy = 1) (impliesRolling = 1) (ashException = 1)) r)) ∧
    (∀ (small same heavy delayForWake : UInt64),
      Runs false env m 17 store
        ([small, same, heavy, delayForWake].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (small ≤ 1 ∧ same ≤ 1 ∧ heavy ≤ 1 ∧ delayForWake ≤ 1)
      (HoldForWake (small = 1) (same = 1) (heavy = 1) (delayForWake = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro conflict full ceiling visibility
    exact (coexist_call env store conflict full ceiling visibility).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, coexist conflict full ceiling visibility, hv,
        coexist_exact conflict full ceiling visibility⟩
  · intro intersection visible verified departures
    exact (point_call env store intersection visible verified departures).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, point intersection visible verified departures, hv,
        point_exact intersection visible verified departures⟩
  · intro night intersection approved directive departures sole
    exact (afterDark_call env store night intersection approved directive departures sole).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, afterDark night intersection approved directive departures sole, hv,
        afterDark_exact night intersection approved directive departures sole⟩
  · intro day another staffed
    exact (concurrent_call env store day another staffed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, concurrent day another staffed, hv,
        concurrent_exact day another staffed⟩
  · intro navy across
    exact (intersect_call env store navy across).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, intersect navy across, hv,
        intersect_exact navy across⟩
  · intro issued landed takingOff visible
    exact (traffic_call env store issued landed takingOff visible).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, traffic issued landed takingOff visible, hv,
        traffic_exact issued landed takingOff visible⟩
  · intro present flying departingInformed
    exact (closest_call env store present flying departingInformed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, closest present flying departingInformed, hv,
        closest_exact present flying departingInformed⟩
  · intro present lineup informed
    exact (adviseArrival_call env store present lineup informed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, adviseArrival present lineup informed, hv,
        adviseArrival_exact present lineup informed⟩
  · intro position delivery holdShort holdPosition
    exact (amend_call env store position delivery holdShort holdPosition).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, amend position delivery holdShort holdPosition, hv,
        amend_exact position delivery holdShort holdPosition⟩
  · intro inPosition military cleared continueHold taxiOff
    exact (additional_call env store inPosition military cleared continueHold taxiOff).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, additional inPosition military cleared continueHold taxiOff, hv,
        additional_exact inPosition military cleared continueHold taxiOff⟩
  · intro intersection mixed intersectionNamed endNamed
    exact (location_call env store intersection mixed intersectionNamed endNamed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, location intersection mixed intersectionNamed endNamed, hv,
        location_exact intersection mixed intersectionNamed endNamed⟩
  · intro temporary permanent published fullLength shortenedAfter
    exact (lengthWords_call env store temporary permanent published fullLength shortenedAfter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lengthWords temporary permanent published fullLength shortenedAfter, hv,
        lengthWords_exact temporary permanent published fullLength shortenedAfter⟩
  · intro complete noRoom noMarks cannotFinish named
    exact (priorCrossing_call env store complete noRoom noMarks cannotFinish named).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, priorCrossing complete noRoom noMarks cannotFinish named, hv,
        priorCrossing_exact complete noRoom noMarks cannotFinish named⟩
  · intro age additional
    exact (delay_call env store age additional).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, delay age additional, hv,
        delay_exact age additional⟩
  · intro heavy impliesRolling ashException
    exact (rolling_call env store heavy impliesRolling ashException).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, rolling heavy impliesRolling ashException, hv,
        rolling_exact heavy impliesRolling ashException⟩
  · intro small same heavy delayForWake
    exact (holdForWake_call env store small same heavy delayForWake).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, holdForWake small same heavy delayForWake, hv,
        holdForWake_exact small same heavy delayForWake⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Lineup
