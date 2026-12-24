module

public import Demos.ATC.LandingVerified
public import Verified.Call
public import Demos.ATC.LandingProof

@[expose] public section

namespace Demos.ATC.Landing

open Wasm LeanExe.Pipeline


def thresholdCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lead following feet arriving landed airborne clear beyond day landmarks rotor visual : UInt64),
    let out := threshold lead following feet arriving landed airborne clear beyond day landmarks rotor visual
    Runs false env mod 3 store
      ([lead, following, feet, arriving, landed, airborne, clear, beyond, day, landmarks, rotor, visual].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem threshold_call : thresholdCall compiled.module := by
  intro env store lead following feet arriving landed airborne clear beyond day landmarks rotor visual
  have h := compiled.threshold.pure env store (lead, following, feet, arriving, landed, airborne, clear, beyond, day, landmarks, rotor, visual)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def intersectingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (arriving departed past airborne turning clear roll willHold : UInt64),
    let out := intersecting arriving departed past airborne turning clear roll willHold
    Runs false env mod 4 store
      ([arriving, departed, past, airborne, turning, clear, roll, willHold].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem intersecting_call : intersectingCall compiled.module := by
  intro env store arriving departed past airborne turning clear roll willHold
  have h := compiled.intersecting.pure env store (arriving, departed, past, airborne, turning, clear, roll, willHold)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def anticipateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (separated observed expected lineup exceptionMet : UInt64),
    let out := anticipate separated observed expected lineup exceptionMet
    Runs false env mod 5 store
      ([separated, observed, expected, lineup, exceptionMet].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem anticipate_call : anticipateCall compiled.module := by
  intro env store separated observed expected lineup exceptionMet
  have h := compiled.anticipate.pure env store (separated, observed, expected, lineup, exceptionMet)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def informCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (priorUnreported departureBefore lineup announced : UInt64),
    let out := inform priorUnreported departureBefore lineup announced
    Runs false env mod 6 store
      ([priorUnreported, departureBefore, lineup, announced].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inform_call : informCall compiled.module := by
  intro env store priorUnreported departureBefore lineup announced
  have h := compiled.inform.pure env store (priorUnreported, departureBefore, lineup, announced)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alignmentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (wrong notified instruction timePermits verified needed : UInt64),
    let out := alignment wrong notified instruction timePermits verified needed
    Runs false env mod 7 store
      ([wrong, notified, instruction, timePermits, verified, needed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem alignment_call : alignmentCall compiled.module := by
  intro env store wrong notified instruction timePermits verified needed
  have h := compiled.alignment.pure env store (wrong, notified, instruction, timePermits, verified, needed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def unseenCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable notified restated : UInt64),
    let out := unseen applicable notified restated
    Runs false env mod 8 store
      ([applicable, notified, restated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem unseen_call : unseenCall compiled.module := by
  intro env store applicable notified restated
  have h := compiled.unseen.pure env store (applicable, notified, restated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def turnoffCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (appropriate issued conflict hold : UInt64),
    let out := turnoff appropriate issued conflict hold
    Runs false env mod 9 store
      ([appropriate, issued, conflict, hold].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem turnoff_call : turnoffCall compiled.module := by
  intro env store appropriate issued conflict hold
  have h := compiled.turnoff.pure env store (appropriate, issued, conflict, hold)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def localTaxiCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (beforeHandoff entry instructions : UInt64),
    let out := localTaxi beforeHandoff entry instructions
    Runs false env mod 10 store
      ([beforeHandoff, entry, instructions].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem localTaxi_call : localTaxiCall compiled.module := by
  intro env store beforeHandoff entry instructions
  have h := compiled.localTaxi.pure env store (beforeHandoff, entry, instructions)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def junctionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (required ground tower : UInt64),
    let out := junction required ground tower
    Runs false env mod 11 store
      ([required, ground, tower].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem junction_call : junctionCall compiled.module := by
  intro env store required ground tower
  have h := compiled.junction.pure env store (required, ground, tower)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def requestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (issued readback requested : UInt64),
    let out := request issued readback requested
    Runs false env mod 12 store
      ([issued, readback, requested].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem request_call : requestCall compiled.module := by
  intro env store issued readback requested
  have h := compiled.request.pure env store (issued, readback, requested)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lowCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (height holding departing people advised : UInt64),
    let out := low height holding departing people advised
    Runs false env mod 13 store
      ([height, holding, departing, people, advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem low_call : lowCall compiled.module := by
  intro env store height holding departing people advised
  have h := compiled.low.pure env store (height, holding, departing, people, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "threshold", 3), (0, "intersecting", 4), (0, "anticipate", 5), (0, "inform", 6), (0, "alignment", 7), (0, "unseen", 8), (0, "turnoff", 9), (0, "localTaxi", 10), (0, "junction", 11), (0, "request", 12), (0, "low", 13),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "threshold" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 12 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "intersecting" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "anticipate" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inform" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "alignment" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "unseen" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "turnoff" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "localTaxi" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "junction" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "request" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "low" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    thresholdCall mod ∧ intersectingCall mod ∧ anticipateCall mod ∧ informCall mod ∧ alignmentCall mod ∧ unseenCall mod ∧ turnoffCall mod ∧ localTaxiCall mod ∧ junctionCall mod ∧ requestCall mod ∧ lowCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, threshold_call, intersecting_call, anticipate_call, inform_call, alignment_call, unseen_call, turnoff_call, localTaxi_call, junction_call, request_call, low_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (lead following feet arriving landed airborne clear beyond day landmarks rotor visual : UInt64),
      Runs false env m 3 store
        ([lead, following, feet, arriving, landed, airborne, clear, beyond, day, landmarks, rotor, visual].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ arriving ≤ 1 ∧ landed ≤
              1 ∧ airborne ≤ 1 ∧ clear ≤ 1 ∧ beyond ≤ 1 ∧ day ≤ 1 ∧ landmarks ≤ 1 ∧ rotor ≤ 1 ∧
              visual ≤ 1)
      (Threshold lead.toNat following.toNat feet.toNat (arriving = 1) (landed = 1) (airborne =
              1) (clear = 1) (beyond = 1) (day = 1) (landmarks = 1) (rotor = 1) (visual = 1)) r)) ∧
    (∀ (arriving departed past airborne turning clear roll willHold : UInt64),
      Runs false env m 4 store
        ([arriving, departed, past, airborne, turning, clear, roll, willHold].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (arriving ≤ 1 ∧ departed ≤ 1 ∧ past ≤ 1 ∧ airborne ≤ 1 ∧ turning ≤ 1 ∧ clear ≤
              1 ∧ roll ≤ 1 ∧ willHold ≤ 1)
      (Intersecting (arriving = 1) (departed = 1) (past = 1) (airborne = 1) (turning = 1) (clear
              = 1) (roll = 1) (willHold = 1)) r)) ∧
    (∀ (separated observed expected lineup exceptionMet : UInt64),
      Runs false env m 5 store
        ([separated, observed, expected, lineup, exceptionMet].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (separated ≤ 1 ∧ observed ≤ 1 ∧ expected ≤ 1 ∧ lineup ≤ 1 ∧ exceptionMet ≤ 1)
      (Anticipate (separated = 1) (observed = 1) (expected = 1) (lineup = 1) (exceptionMet = 1))
              r)) ∧
    (∀ (priorUnreported departureBefore lineup announced : UInt64),
      Runs false env m 6 store
        ([priorUnreported, departureBefore, lineup, announced].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (priorUnreported ≤ 1 ∧ departureBefore ≤ 1 ∧ lineup ≤ 1 ∧ announced ≤ 1)
      (Inform (priorUnreported = 1) (departureBefore = 1) (lineup = 1) (announced = 1)) r)) ∧
    (∀ (wrong notified instruction timePermits verified needed : UInt64),
      Runs false env m 7 store
        ([wrong, notified, instruction, timePermits, verified, needed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (wrong ≤ 1 ∧ notified ≤ 1 ∧ instruction ≤ 1 ∧ timePermits ≤ 1 ∧ verified ≤ 1 ∧
              needed ≤ 1)
      (Alignment (wrong = 1) (notified = 1) (instruction = 1) (timePermits = 1) (verified = 1)
              (needed = 1)) r)) ∧
    (∀ (applicable notified restated : UInt64),
      Runs false env m 8 store
        ([applicable, notified, restated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ notified ≤ 1 ∧ restated ≤ 1)
      (Unseen (applicable = 1) (notified = 1) (restated = 1)) r)) ∧
    (∀ (appropriate issued conflict hold : UInt64),
      Runs false env m 9 store
        ([appropriate, issued, conflict, hold].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (appropriate ≤ 1 ∧ issued ≤ 1 ∧ conflict ≤ 1 ∧ hold ≤ 1)
      (Turnoff (appropriate = 1) (issued = 1) (conflict = 1) (hold = 1)) r)) ∧
    (∀ (beforeHandoff entry instructions : UInt64),
      Runs false env m 10 store
        ([beforeHandoff, entry, instructions].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (beforeHandoff ≤ 1 ∧ entry ≤ 1 ∧ instructions ≤ 1)
      (LocalTaxi (beforeHandoff = 1) (entry = 1) (instructions = 1)) r)) ∧
    (∀ (required ground tower : UInt64),
      Runs false env m 11 store
        ([required, ground, tower].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (required ≤ 1 ∧ ground ≤ 1 ∧ tower ≤ 1)
      (Junction (required = 1) (ground = 1) (tower = 1)) r)) ∧
    (∀ (issued readback requested : UInt64),
      Runs false env m 12 store
        ([issued, readback, requested].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (issued ≤ 1 ∧ readback ≤ 1 ∧ requested ≤ 1)
      (Request (issued = 1) (readback = 1) (requested = 1)) r)) ∧
    (∀ (height holding departing people advised : UInt64),
      Runs false env m 13 store
        ([height, holding, departing, people, advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (holding ≤ 1 ∧ departing ≤ 1 ∧ people ≤ 1 ∧ advised ≤ 1)
      (Low height.toNat (holding = 1) (departing = 1) (people = 1) (advised = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lead following feet arriving landed airborne clear beyond day landmarks rotor visual
    exact (threshold_call env store lead following feet arriving landed airborne clear beyond day landmarks rotor visual).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, threshold lead following feet arriving landed airborne clear beyond day landmarks rotor visual, hv,
        threshold_exact lead following feet arriving landed airborne clear beyond day landmarks rotor visual⟩
  · intro arriving departed past airborne turning clear roll willHold
    exact (intersecting_call env store arriving departed past airborne turning clear roll willHold).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, intersecting arriving departed past airborne turning clear roll willHold, hv,
        intersecting_exact arriving departed past airborne turning clear roll willHold⟩
  · intro separated observed expected lineup exceptionMet
    exact (anticipate_call env store separated observed expected lineup exceptionMet).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, anticipate separated observed expected lineup exceptionMet, hv,
        anticipate_exact separated observed expected lineup exceptionMet⟩
  · intro priorUnreported departureBefore lineup announced
    exact (inform_call env store priorUnreported departureBefore lineup announced).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inform priorUnreported departureBefore lineup announced, hv,
        inform_exact priorUnreported departureBefore lineup announced⟩
  · intro wrong notified instruction timePermits verified needed
    exact (alignment_call env store wrong notified instruction timePermits verified needed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, alignment wrong notified instruction timePermits verified needed, hv,
        alignment_exact wrong notified instruction timePermits verified needed⟩
  · intro applicable notified restated
    exact (unseen_call env store applicable notified restated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, unseen applicable notified restated, hv,
        unseen_exact applicable notified restated⟩
  · intro appropriate issued conflict hold
    exact (turnoff_call env store appropriate issued conflict hold).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, turnoff appropriate issued conflict hold, hv,
        turnoff_exact appropriate issued conflict hold⟩
  · intro beforeHandoff entry instructions
    exact (localTaxi_call env store beforeHandoff entry instructions).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, localTaxi beforeHandoff entry instructions, hv,
        localTaxi_exact beforeHandoff entry instructions⟩
  · intro required ground tower
    exact (junction_call env store required ground tower).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, junction required ground tower, hv,
        junction_exact required ground tower⟩
  · intro issued readback requested
    exact (request_call env store issued readback requested).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, request issued readback requested, hv,
        request_exact issued readback requested⟩
  · intro height holding departing people advised
    exact (low_call env store height holding departing people advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, low height holding departing people advised, hv,
        low_exact height holding departing people advised⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Landing
