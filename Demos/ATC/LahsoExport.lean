module

public import Demos.ATC.LahsoVerified
public import Verified.Call
public import Demos.ATC.LahsoProof

@[expose] public section

namespace Demos.ATC.Lahso

open Wasm LeanExe.Pipeline


def lengthTestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (g e specific measured published lda : UInt64),
    let out := lengthTest g e specific measured published lda
    Runs false env mod 4 store
      ([g, e, specific, measured, published, lda].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lengthTest_call : lengthTestCall compiled.module := by
  intro env store g e specific measured published lda
  have h := compiled.lengthTest.pure env store (g, e, specific, measured, published, lda)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def longDistanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (g e specific letter : UInt64),
    let out := longDistance g e specific letter
    Runs false env mod 5 store
      ([g, e, specific, letter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem longDistance_call : longDistanceCall compiled.module := by
  intro env store g e specific letter
  have h := compiled.longDistance.pure env store (g, e, specific, letter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def configurationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approved listed agreement eligible adverse : UInt64),
    let out := configuration approved listed agreement eligible adverse
    Runs false env mod 6 store
      ([approved, listed, agreement, eligible, adverse].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem configuration_call : configurationCall compiled.module := by
  intro env store approved listed agreement eligible adverse
  have h := compiled.configuration.pure env store (approved, listed, agreement, eligible, adverse)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def geometryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (departure distance procedure : UInt64),
    let out := geometry departure distance procedure
    Runs false env mod 7 store
      ([departure, distance, procedure].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem geometry_call : geometryCall compiled.module := by
  intro env store departure distance procedure
  have h := compiled.geometry.pure env store (departure, distance, procedure)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def conditionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (dry clean belowGood : UInt64),
    let out := condition dry clean belowGood
    Runs false env mod 8 store
      ([dry, clean, belowGood].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem condition_call : conditionCall compiled.module := by
  intro env store dry clean belowGood
  have h := compiled.condition.pure env store (dry, clean, belowGood)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def windCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tail tenths : UInt64),
    let out := wind tail tenths
    Runs false env mod 9 store
      ([tail, tenths].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem wind_call : windCall compiled.module := by
  intro env store tail tenths
  have h := compiled.wind.pure env store (tail, tenths)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def resumeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (reported elapsed broadcast removed : UInt64),
    let out := resume reported elapsed broadcast removed
    Runs false env mod 10 store
      ([reported, elapsed, broadcast, removed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem resume_call : resumeCall compiled.module := by
  intro env store reported elapsed broadcast removed
  have h := compiled.resume.pure env store (reported, elapsed, broadcast, removed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def guidanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (carrier night electronic visual : UInt64),
    let out := guidance carrier night electronic visual
    Runs false env mod 11 store
      ([carrier, night, electronic, visual].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem guidance_call : guidanceCall compiled.module := by
  intro env store carrier night electronic visual
  have h := compiled.guidance.pure env store (carrier, night, electronic, visual)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def weatherCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (carrier visual special ceiling visibility ceilingMin visibilityMin : UInt64),
    let out := weather carrier visual special ceiling visibility ceilingMin visibilityMin
    Runs false env mod 12 store
      ([carrier, visual, special, ceiling, visibility, ceilingMin,
      visibilityMin].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem weather_call : weatherCall compiled.module := by
  intro env store carrier visual special ceiling visibility ceilingMin visibilityMin
  have h := compiled.weather.pure env store (carrier, visual, special, ceiling, visibility,
      ceilingMin, visibilityMin)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pointCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (points markings bothInstalled working lights : UInt64),
    let out := point points markings bothInstalled working lights
    Runs false env mod 13 store
      ([points, markings, bothInstalled, working, lights].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem point_call : pointCall compiled.module := by
  intro env store points markings bothInstalled working lights
  have h := compiled.point.pure env store (points, markings, bothInstalled, working, lights)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def barCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (carrier night signOut on failed : UInt64),
    let out := bar carrier night signOut on failed
    Runs false env mod 14 store
      ([carrier, night, signOut, on, failed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem bar_call : barCall compiled.module := by
  intro env store carrier night signOut on failed
  have h := compiled.bar.pure env store (carrier, night, signOut, on, failed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def broadcastCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (mode named on : UInt64),
    let out := broadcast mode named on
    Runs false env mod 15 store
      ([mode, named, on].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem broadcast_call : broadcastCall compiled.module := by
  intro env store mode named on
  have h := compiled.broadcast.pure env store (mode, named, on)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def crewCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (student experimental helicopter requested : UInt64),
    let out := crew student experimental helicopter requested
    Runs false env mod 16 store
      ([student, experimental, helicopter, requested].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem crew_call : crewCall compiled.module := by
  intro env store student experimental helicopter requested
  have h := compiled.crew.pure env store (student, experimental, helicopter, requested)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def announcementCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (atis announced closed previous timely : UInt64),
    let out := announcement atis announced closed previous timely
    Runs false env mod 17 store
      ([atis, announced, closed, previous, timely].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem announcement_call : announcementCall compiled.module := by
  intro env store atis announced closed previous timely
  have h := compiled.announcement.pure env store (atis, announced, closed, previous, timely)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lesserCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (simultaneous known noLoss lighter : UInt64),
    let out := lesser simultaneous known noLoss lighter
    Runs false env mod 18 store
      ([simultaneous, known, noLoss, lighter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lesser_call : lesserCall compiled.module := by
  intro env store simultaneous known noLoss lighter
  have h := compiled.lesser.pure env store (simultaneous, known, noLoss, lighter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (directed first second ackFirst ackSecond time byClearance : UInt64),
    let out := traffic directed first second ackFirst ackSecond time byClearance
    Runs false env mod 19 store
      ([directed, first, second, ackFirst, ackSecond, time,
      byClearance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem traffic_call : trafficCall compiled.module := by
  intro env store directed first second ackFirst ackSecond time byClearance
  have h := compiled.traffic.pure env store (directed, first, second, ackFirst, ackSecond, time, byClearance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def crossingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (cross beyond informed acknowledged : UInt64),
    let out := crossing cross beyond informed acknowledged
    Runs false env mod 20 store
      ([cross, beyond, informed, acknowledged].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem crossing_call : crossingCall compiled.module := by
  intro env store cross beyond informed acknowledged
  have h := compiled.crossing.pure env store (cross, beyond, informed, acknowledged)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "lengthTest", 4), (0, "longDistance", 5),
      (0, "configuration", 6), (0, "geometry", 7), (0, "condition", 8), (0, "wind", 9),
      (0, "resume", 10), (0, "guidance", 11), (0, "weather", 12), (0, "point", 13),
      (0, "bar", 14), (0, "broadcast", 15), (0, "crew", 16), (0, "announcement", 17),
      (0, "lesser", 18), (0, "traffic", 19), (0, "crossing", 20),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "lengthTest" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "longDistance" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "configuration" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "geometry" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "condition" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "wind" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "resume" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "guidance" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "weather" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "point" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "bar" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "broadcast" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "crew" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "announcement" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lesser" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "traffic" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "crossing" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    lengthTestCall mod ∧ longDistanceCall mod ∧ configurationCall mod ∧ geometryCall mod ∧
      conditionCall mod ∧ windCall mod ∧ resumeCall mod ∧ guidanceCall mod ∧ weatherCall mod ∧
      pointCall mod ∧ barCall mod ∧ broadcastCall mod ∧ crewCall mod ∧ announcementCall mod ∧
      lesserCall mod ∧ trafficCall mod ∧ crossingCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, lengthTest_call, longDistance_call, configuration_call, geometry_call,
      condition_call, wind_call, resume_call, guidance_call, weather_call, point_call, bar_call,
      broadcast_call, crew_call, announcement_call, lesser_call, traffic_call, crossing_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (g e specific measured published lda : UInt64),
      Runs false env m 4 store
        ([g, e, specific, measured, published, lda].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (g ≤ 10 ∧ published ≤ 1)
      (LengthTest g.toNat e.toNat specific.toNat measured.toNat (published = 1) lda.toNat) r)) ∧
    (∀ (g e specific letter : UInt64),
      Runs false env m 5 store
        ([g, e, specific, letter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (g ≤ 10 ∧ letter ≤ 1)
      (LongDistance g.toNat e.toNat specific.toNat (letter = 1)) r)) ∧
    (∀ (approved listed agreement eligible adverse : UInt64),
      Runs false env m 6 store
        ([approved, listed, agreement, eligible, adverse].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approved ≤ 1 ∧ listed ≤ 1 ∧ agreement ≤ 1 ∧ eligible ≤ 1 ∧ adverse ≤ 1)
      (Configuration (approved = 1) (listed = 1) (agreement = 1) (eligible = 1) (adverse = 1)) r)) ∧
    (∀ (departure distance procedure : UInt64),
      Runs false env m 7 store
        ([departure, distance, procedure].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (departure ≤ 1 ∧ procedure ≤ 1)
      (Geometry (departure = 1) distance.toNat (procedure = 1)) r)) ∧
    (∀ (dry clean belowGood : UInt64),
      Runs false env m 8 store
        ([dry, clean, belowGood].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (dry ≤ 1 ∧ clean ≤ 1 ∧ belowGood ≤ 1)
      (Condition (dry = 1) (clean = 1) (belowGood = 1)) r)) ∧
    (∀ (tail tenths : UInt64),
      Runs false env m 9 store
        ([tail, tenths].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (tail ≤ 1)
      (Wind (tail = 1) tenths.toNat) r)) ∧
    (∀ (reported elapsed broadcast removed : UInt64),
      Runs false env m 10 store
        ([reported, elapsed, broadcast, removed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (reported ≤ 1 ∧ broadcast ≤ 1 ∧ removed ≤ 1)
      (Resume (reported = 1) elapsed.toNat (broadcast = 1) (removed = 1)) r)) ∧
    (∀ (carrier night electronic visual : UInt64),
      Runs false env m 11 store
        ([carrier, night, electronic, visual].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (carrier ≤ 1 ∧ night ≤ 1 ∧ electronic ≤ 1 ∧ visual ≤ 1)
      (Guidance (carrier = 1) (night = 1) (electronic = 1) (visual = 1)) r)) ∧
    (∀ (carrier visual special ceiling visibility ceilingMin visibilityMin : UInt64),
      Runs false env m 12 store
        ([carrier, visual, special, ceiling, visibility, ceilingMin, visibilityMin].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (carrier ≤ 1 ∧ visual ≤ 1 ∧ special ≤ 1)
      (Weather (carrier = 1) (visual = 1) (special = 1) ceiling.toNat visibility.toNat
              ceilingMin.toNat visibilityMin.toNat) r)) ∧
    (∀ (points markings bothInstalled working lights : UInt64),
      Runs false env m 13 store
        ([points, markings, bothInstalled, working, lights].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (markings ≤ 1 ∧ bothInstalled ≤ 1 ∧ working ≤ 2 ∧ lights ≤ 1)
      (Point points.toNat (markings = 1) (bothInstalled = 1) working.toNat (lights = 1)) r)) ∧
    (∀ (carrier night signOut on failed : UInt64),
      Runs false env m 14 store
        ([carrier, night, signOut, on, failed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (carrier ≤ 1 ∧ night ≤ 1 ∧ signOut ≤ 1 ∧ on ≤ 1)
      (Bar (carrier = 1) (night = 1) (signOut = 1) (on = 1) failed.toNat) r)) ∧
    (∀ (mode named on : UInt64),
      Runs false env m 15 store
        ([mode, named, on].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (mode ≤ 2 ∧ named ≤ 1 ∧ on ≤ 1)
      (Broadcast mode.toNat (named = 1) (on = 1)) r)) ∧
    (∀ (student experimental helicopter requested : UInt64),
      Runs false env m 16 store
        ([student, experimental, helicopter, requested].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (student ≤ 1 ∧ experimental ≤ 1 ∧ helicopter ≤ 1 ∧ requested ≤ 1)
      (Crew (student = 1) (experimental = 1) (helicopter = 1) (requested = 1)) r)) ∧
    (∀ (atis announced closed previous timely : UInt64),
      Runs false env m 17 store
        ([atis, announced, closed, previous, timely].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (atis ≤ 1 ∧ announced ≤ 1 ∧ closed ≤ 1 ∧ previous ≤ 1 ∧ timely ≤ 1)
      (Announcement (atis = 1) (announced = 1) (closed = 1) (previous = 1) (timely = 1)) r)) ∧
    (∀ (simultaneous known noLoss lighter : UInt64),
      Runs false env m 18 store
        ([simultaneous, known, noLoss, lighter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (simultaneous ≤ 1 ∧ known ≤ 1 ∧ noLoss ≤ 1 ∧ lighter ≤ 1)
      (Lesser (simultaneous = 1) (known = 1) (noLoss = 1) (lighter = 1)) r)) ∧
    (∀ (directed first second ackFirst ackSecond time byClearance : UInt64),
      Runs false env m 19 store
        ([directed, first, second, ackFirst, ackSecond, time, byClearance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (directed ≤ 1 ∧ first ≤ 1 ∧ second ≤ 1 ∧ ackFirst ≤ 1 ∧ ackSecond ≤ 1 ∧ time ≤
              1 ∧ byClearance ≤ 1)
      (Traffic (directed = 1) (first = 1) (second = 1) (ackFirst = 1) (ackSecond = 1) (time = 1)
              (byClearance = 1)) r)) ∧
    (∀ (cross beyond informed acknowledged : UInt64),
      Runs false env m 20 store
        ([cross, beyond, informed, acknowledged].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (cross ≤ 1 ∧ beyond ≤ 1 ∧ informed ≤ 1 ∧ acknowledged ≤ 1)
      (Crossing (cross = 1) (beyond = 1) (informed = 1) (acknowledged = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g e specific measured published lda
    exact (lengthTest_call env store g e specific measured published lda).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lengthTest g e specific measured published lda, hv,
        lengthTest_exact g e specific measured published lda⟩
  · intro g e specific letter
    exact (longDistance_call env store g e specific letter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, longDistance g e specific letter, hv,
        longDistance_exact g e specific letter⟩
  · intro approved listed agreement eligible adverse
    exact (configuration_call env store approved listed agreement eligible adverse).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, configuration approved listed agreement eligible adverse, hv,
        configuration_exact approved listed agreement eligible adverse⟩
  · intro departure distance procedure
    exact (geometry_call env store departure distance procedure).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, geometry departure distance procedure, hv,
        geometry_exact departure distance procedure⟩
  · intro dry clean belowGood
    exact (condition_call env store dry clean belowGood).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, condition dry clean belowGood, hv,
        condition_exact dry clean belowGood⟩
  · intro tail tenths
    exact (wind_call env store tail tenths).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, wind tail tenths, hv,
        wind_exact tail tenths⟩
  · intro reported elapsed broadcast removed
    exact (resume_call env store reported elapsed broadcast removed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, resume reported elapsed broadcast removed, hv,
        resume_exact reported elapsed broadcast removed⟩
  · intro carrier night electronic visual
    exact (guidance_call env store carrier night electronic visual).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, guidance carrier night electronic visual, hv,
        guidance_exact carrier night electronic visual⟩
  · intro carrier visual special ceiling visibility ceilingMin visibilityMin
    exact (weather_call env store carrier visual special ceiling visibility ceilingMin visibilityMin).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      weather carrier visual special ceiling visibility ceilingMin visibilityMin, hv,
        weather_exact carrier visual special ceiling visibility ceilingMin visibilityMin⟩
  · intro points markings bothInstalled working lights
    exact (point_call env store points markings bothInstalled working lights).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, point points markings bothInstalled working lights, hv,
        point_exact points markings bothInstalled working lights⟩
  · intro carrier night signOut on failed
    exact (bar_call env store carrier night signOut on failed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, bar carrier night signOut on failed, hv,
        bar_exact carrier night signOut on failed⟩
  · intro mode named on
    exact (broadcast_call env store mode named on).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, broadcast mode named on, hv,
        broadcast_exact mode named on⟩
  · intro student experimental helicopter requested
    exact (crew_call env store student experimental helicopter requested).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, crew student experimental helicopter requested, hv,
        crew_exact student experimental helicopter requested⟩
  · intro atis announced closed previous timely
    exact (announcement_call env store atis announced closed previous timely).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, announcement atis announced closed previous timely, hv,
        announcement_exact atis announced closed previous timely⟩
  · intro simultaneous known noLoss lighter
    exact (lesser_call env store simultaneous known noLoss lighter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lesser simultaneous known noLoss lighter, hv,
        lesser_exact simultaneous known noLoss lighter⟩
  · intro directed first second ackFirst ackSecond time byClearance
    exact (traffic_call env store directed first second ackFirst ackSecond time byClearance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, traffic directed first second ackFirst ackSecond time byClearance, hv,
        traffic_exact directed first second ackFirst ackSecond time byClearance⟩
  · intro cross beyond informed acknowledged
    exact (crossing_call env store cross beyond informed acknowledged).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, crossing cross beyond informed acknowledged, hv,
        crossing_exact cross beyond informed acknowledged⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Lahso
