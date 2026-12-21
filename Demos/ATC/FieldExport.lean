module

public import Demos.ATC.FieldVerified
public import Verified.Call
public import Demos.ATC.FieldProof

@[expose] public section

namespace Demos.ATC.Field

open Wasm LeanExe.Pipeline


def codesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (first middle last sentFirst sentMiddle sentLast reversed opposite notice atis : UInt64),
    let out := codes first middle last sentFirst sentMiddle sentLast reversed opposite notice atis
    Runs false env mod 2 store
      ([first, middle, last, sentFirst, sentMiddle, sentLast, reversed, opposite, notice,
      atis].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem codes_call : codesCall compiled.module := by
  intro env store first middle last sentFirst sentMiddle sentLast reversed opposite notice atis
  have h := compiled.codes.pure env store (first, middle, last, sentFirst, sentMiddle, sentLast,
      reversed, opposite, notice, atis)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def broadcastCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (onAir runway reportTime : UInt64),
    let out := broadcast onAir runway reportTime
    Runs false env mod 3 store
      ([onAir, runway, reportTime].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem broadcast_call : broadcastCall compiled.module := by
  intro env store onAir runway reportTime
  have h := compiled.broadcast.pure env store (onAir, runway, reportTime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def updateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (currentAtis verbal : UInt64),
    let out := update currentAtis verbal
    Runs false env mod 4 store
      ([currentAtis, verbal].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem update_call : updateCall compiled.module := by
  intro env store currentAtis verbal
  have h := compiled.update.pure env store (currentAtis, verbal)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ficonCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested workload issued : UInt64),
    let out := ficon requested workload issued
    Runs false env mod 5 store
      ([requested, workload, issued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ficon_call : ficonCall compiled.module := by
  intro env store requested workload issued
  have h := compiled.ficon.pure env store (requested, workload, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def accumulationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (operatorSource pilotSource factual depthReport : UInt64),
    let out := accumulation operatorSource pilotSource factual depthReport
    Runs false env mod 6 store
      ([operatorSource, pilotSource, factual, depthReport].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem accumulation_call : accumulationCall compiled.module := by
  intro env store operatorSource pilotSource factual depthReport
  have h := compiled.accumulation.pure env store (operatorSource, pilotSource, factual, depthReport)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def closedIlsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (used stepAllowed loss : UInt64),
    let out := closedIls used stepAllowed loss
    Runs false env mod 7 store
      ([used, stepAllowed, loss].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem closedIls_call : closedIlsCall compiled.module := by
  intro env store used stepAllowed loss
  have h := compiled.closedIls.pure env store (used, stepAllowed, loss)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def classifyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (quality asked : UInt64),
    let out := classify quality asked
    Runs false env mod 8 store
      ([quality, asked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem classify_call : classifyCall compiled.module := by
  intro env store quality asked
  have h := compiled.classify.pure env store (quality, asked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def brakingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (quality issued aircraftType portion described : UInt64),
    let out := braking quality issued aircraftType portion described
    Runs false env mod 9 store
      ([quality, issued, aircraftType, portion, described].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem braking_call : brakingCall compiled.module := by
  intro env store quality issued aircraftType portion described
  have h := compiled.braking.pure env store (quality, issued, aircraftType, portion, described)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def readingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (service requested sent : UInt64),
    let out := reading service requested sent
    Runs false env mod 10 store
      ([service, requested, sent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reading_call : readingCall compiled.module := by
  intro env store service requested sent
  have h := compiled.reading.pure env store (service, requested, sent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def brakeAtisCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (quality compound weather announced : UInt64),
    let out := brakeAtis quality compound weather announced
    Runs false env mod 11 store
      ([quality, compound, weather, announced].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem brakeAtis_call : brakeAtisCall compiled.module := by
  intro env store quality compound weather announced
  have h := compiled.brakeAtis.pure env store (quality, compound, weather, announced)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def latestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (report latestSent timely absenceSent : UInt64),
    let out := latest report latestSent timely absenceSent
    Runs false env mod 12 store
      ([report, latestSent, timely, absenceSent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem latest_call : latestCall compiled.module := by
  intro env store report latestSent timely absenceSent
  have h := compiled.latest.pure env store (report, latestSent, timely, absenceSent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def weightCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (superHeavy possible included : UInt64),
    let out := weight superHeavy possible included
    Runs false env mod 13 store
      ([superHeavy, possible, included].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem weight_call : weightCall compiled.module := by
  intro env store superHeavy possible included
  have h := compiled.weight.pure env store (superHeavy, possible, included)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def operatorNoticeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (quality notified : UInt64),
    let out := operatorNotice quality notified
    Runs false env mod 14 store
      ([quality, notified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem operatorNotice_call : operatorNoticeCall compiled.module := by
  intro env store quality notified
  have h := compiled.operatorNotice.pure env store (quality, notified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "codes", 2), (0, "broadcast", 3), (0, "update", 4),
      (0, "ficon", 5), (0, "accumulation", 6), (0, "closedIls", 7), (0, "classify", 8),
      (0, "braking", 9), (0, "reading", 10), (0, "brakeAtis", 11), (0, "latest", 12),
      (0, "weight", 13), (0, "operatorNotice", 14),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "codes" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 10 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "broadcast" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "update" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ficon" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "accumulation" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "closedIls" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "classify" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "braking" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reading" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "brakeAtis" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "latest" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "weight" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "operatorNotice" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    codesCall mod ∧ broadcastCall mod ∧ updateCall mod ∧ ficonCall mod ∧ accumulationCall mod ∧
      closedIlsCall mod ∧ classifyCall mod ∧ brakingCall mod ∧ readingCall mod ∧
      brakeAtisCall mod ∧ latestCall mod ∧ weightCall mod ∧ operatorNoticeCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, codes_call, broadcast_call, update_call, ficon_call, accumulation_call,
      closedIls_call, classify_call, braking_call, reading_call, brakeAtis_call, latest_call,
      weight_call, operatorNotice_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (first middle last sentFirst sentMiddle sentLast reversed opposite notice atis : UInt64),
      Runs false env m 2 store
        ([first, middle, last, sentFirst, sentMiddle, sentLast, reversed, opposite, notice,
      atis].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ first ∧ first ≤ 6 ∧ 1 ≤ middle ∧ middle ≤ 6 ∧ 1 ≤ last ∧ last ≤ 6 ∧ 1 ≤
              sentFirst ∧ sentFirst ≤ 6 ∧ 1 ≤ sentMiddle ∧ sentMiddle ≤ 6 ∧ 1 ≤ sentLast ∧
              sentLast ≤ 6 ∧ reversed ≤ 1 ∧ opposite ≤ 1 ∧ notice ≤ 1 ∧ atis ≤ 1)
      (Codes first.toNat middle.toNat last.toNat sentFirst.toNat sentMiddle.toNat sentLast.toNat
              (reversed = 1) (opposite = 1) (notice = 1) (atis = 1)) r)) ∧
    (∀ (onAir runway reportTime : UInt64),
      Runs false env m 3 store
        ([onAir, runway, reportTime].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (onAir ≤ 1 ∧ runway ≤ 1 ∧ reportTime ≤ 1)
      (Broadcast (onAir = 1) (runway = 1) (reportTime = 1)) r)) ∧
    (∀ (currentAtis verbal : UInt64),
      Runs false env m 4 store
        ([currentAtis, verbal].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (currentAtis ≤ 1 ∧ verbal ≤ 1)
      (Update (currentAtis = 1) (verbal = 1)) r)) ∧
    (∀ (requested workload issued : UInt64),
      Runs false env m 5 store
        ([requested, workload, issued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ workload ≤ 1 ∧ issued ≤ 1)
      (Ficon (requested = 1) (workload = 1) (issued = 1)) r)) ∧
    (∀ (operatorSource pilotSource factual depthReport : UInt64),
      Runs false env m 6 store
        ([operatorSource, pilotSource, factual, depthReport].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (operatorSource ≤ 1 ∧ pilotSource ≤ 1 ∧ factual ≤ 1 ∧ depthReport ≤ 1)
      (Accumulation (operatorSource = 1) (pilotSource = 1) (factual = 1) (depthReport = 1)) r)) ∧
    (∀ (used stepAllowed loss : UInt64),
      Runs false env m 7 store
        ([used, stepAllowed, loss].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (used ≤ 1 ∧ stepAllowed ≤ 1 ∧ loss ≤ 1)
      (ClosedIls (used = 1) (stepAllowed = 1) (loss = 1)) r)) ∧
    (∀ (quality asked : UInt64),
      Runs false env m 8 store
        ([quality, asked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (quality ≤ 6 ∧ asked ≤ 1)
      (Classify quality.toNat (asked = 1)) r)) ∧
    (∀ (quality issued aircraftType portion described : UInt64),
      Runs false env m 9 store
        ([quality, issued, aircraftType, portion, described].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ quality ∧ quality ≤ 6 ∧ issued ≤ 6 ∧ aircraftType ≤ 1 ∧ portion ≤ 1 ∧
              described ≤ 1)
      (Braking quality.toNat issued.toNat (aircraftType = 1) (portion = 1) (described = 1)) r)) ∧
    (∀ (service requested sent : UInt64),
      Runs false env m 10 store
        ([service, requested, sent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (service ≤ 1 ∧ requested ≤ 1 ∧ sent ≤ 1)
      (Reading (service = 1) (requested = 1) (sent = 1)) r)) ∧
    (∀ (quality compound weather announced : UInt64),
      Runs false env m 11 store
        ([quality, compound, weather, announced].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (quality ≤ 6 ∧ compound ≤ 1 ∧ weather ≤ 1 ∧ announced ≤ 1)
      (BrakeAtis quality.toNat (compound = 1) (weather = 1) (announced = 1)) r)) ∧
    (∀ (report latestSent timely absenceSent : UInt64),
      Runs false env m 12 store
        ([report, latestSent, timely, absenceSent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (report ≤ 1 ∧ latestSent ≤ 1 ∧ timely ≤ 1 ∧ absenceSent ≤ 1)
      (Latest (report = 1) (latestSent = 1) (timely = 1) (absenceSent = 1)) r)) ∧
    (∀ (superHeavy possible included : UInt64),
      Runs false env m 13 store
        ([superHeavy, possible, included].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (superHeavy ≤ 1 ∧ possible ≤ 1 ∧ included ≤ 1)
      (Weight (superHeavy = 1) (possible = 1) (included = 1)) r)) ∧
    (∀ (quality notified : UInt64),
      Runs false env m 14 store
        ([quality, notified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (quality ≤ 6 ∧ notified ≤ 1)
      (OperatorNotice quality.toNat (notified = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro first middle last sentFirst sentMiddle sentLast reversed opposite notice atis
    exact (codes_call env store first middle last sentFirst sentMiddle sentLast reversed opposite notice atis).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      codes first middle last sentFirst sentMiddle sentLast reversed opposite notice atis, hv,
        codes_exact first middle last sentFirst sentMiddle sentLast reversed opposite notice atis⟩
  · intro onAir runway reportTime
    exact (broadcast_call env store onAir runway reportTime).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, broadcast onAir runway reportTime, hv,
        broadcast_exact onAir runway reportTime⟩
  · intro currentAtis verbal
    exact (update_call env store currentAtis verbal).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, update currentAtis verbal, hv,
        update_exact currentAtis verbal⟩
  · intro requested workload issued
    exact (ficon_call env store requested workload issued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ficon requested workload issued, hv,
        ficon_exact requested workload issued⟩
  · intro operatorSource pilotSource factual depthReport
    exact (accumulation_call env store operatorSource pilotSource factual depthReport).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, accumulation operatorSource pilotSource factual depthReport, hv,
        accumulation_exact operatorSource pilotSource factual depthReport⟩
  · intro used stepAllowed loss
    exact (closedIls_call env store used stepAllowed loss).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, closedIls used stepAllowed loss, hv,
        closedIls_exact used stepAllowed loss⟩
  · intro quality asked
    exact (classify_call env store quality asked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, classify quality asked, hv,
        classify_exact quality asked⟩
  · intro quality issued aircraftType portion described
    exact (braking_call env store quality issued aircraftType portion described).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, braking quality issued aircraftType portion described, hv,
        braking_exact quality issued aircraftType portion described⟩
  · intro service requested sent
    exact (reading_call env store service requested sent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reading service requested sent, hv,
        reading_exact service requested sent⟩
  · intro quality compound weather announced
    exact (brakeAtis_call env store quality compound weather announced).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, brakeAtis quality compound weather announced, hv,
        brakeAtis_exact quality compound weather announced⟩
  · intro report latestSent timely absenceSent
    exact (latest_call env store report latestSent timely absenceSent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, latest report latestSent timely absenceSent, hv,
        latest_exact report latestSent timely absenceSent⟩
  · intro superHeavy possible included
    exact (weight_call env store superHeavy possible included).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, weight superHeavy possible included, hv,
        weight_exact superHeavy possible included⟩
  · intro quality notified
    exact (operatorNotice_call env store quality notified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, operatorNotice quality notified, hv,
        operatorNotice_exact quality notified⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Field
