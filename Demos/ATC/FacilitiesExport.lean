module

public import Demos.ATC.FacilitiesVerified
public import Verified.Call
public import Demos.ATC.FacilitiesProof

@[expose] public section

namespace Demos.ATC.Facilities

open Wasm LeanExe.Pipeline


def careCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approved maintained promptRepair : UInt64),
    let out := care approved maintained promptRepair
    Runs false env mod 2 store
      ([approved, maintained, promptRepair].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem care_call : careCall compiled.module := by
  intro env store approved maintained promptRepair
  have h := compiled.care.pure env store (approved, maintained, promptRepair)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def edgeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (difference : UInt64),
    let out := edge difference
    Runs false env mod 3 store
      ([difference].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem edge_call : edgeCall compiled.module := by
  intro env store difference
  have h := compiled.edge.pure env store (difference)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def holeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (depth angle diameter : UInt64),
    let out := hole depth angle diameter
    Runs false env mod 4 store
      ([depth, angle, diameter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem hole_call : holeCall compiled.module := by
  intro env store depth angle diameter
  have h := compiled.hole.pure env store (depth, angle, diameter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pavingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (controlSafe noLooseMaterial drained noHazardousPonding : UInt64),
    let out := paving controlSafe noLooseMaterial drained noHazardousPonding
    Runs false env mod 5 store
      ([controlSafe, noLooseMaterial, drained, noHazardousPonding].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem paving_call : pavingCall compiled.module := by
  intro env store controlSafe noLooseMaterial drained noHazardousPonding
  have h := compiled.paving.pure env store (controlSafe, noLooseMaterial, drained, noHazardousPonding)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def materialCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (winter contaminant prompt practicable solvent soon directions : UInt64),
    let out := material winter contaminant prompt practicable solvent soon directions
    Runs false env mod 6 store
      ([winter, contaminant, prompt, practicable, solvent, soon,
      directions].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem material_call : materialCall compiled.module := by
  intro env store winter contaminant prompt practicable solvent soon directions
  have h := compiled.material.pure env store (winter, contaminant, prompt, practicable, solvent,
      soon, directions)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def slopeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (horizontal descent : UInt64),
    let out := slope horizontal descent
    Runs false env mod 7 store
      ([horizontal, descent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem slope_call : slopeCall compiled.module := by
  intro env store horizontal descent
  have h := compiled.slope.pure env store (horizontal, descent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def unpavedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (drainage compacted stable removal : UInt64),
    let out := unpaved drainage compacted stable removal
    Runs false env mod 8 store
      ([drainage, compacted, stable, removal].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem unpaved_call : unpavedCall compiled.module := by
  intro env store drainage compacted stable removal
  have h := compiled.unpaved.pure env store (drainage, compacted, stable, removal)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def depressionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (depth directional damage : UInt64),
    let out := depression depth directional damage
    Runs false env mod 9 store
      ([depth, directional, damage].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem depression_call : depressionCall compiled.module := by
  intro env store depth directional damage
  have h := compiled.depression.pure env store (depth, directional, damage)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def dimensionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (basis old authorized measured : UInt64),
    let out := dimension basis old authorized measured
    Runs false env mod 10 store
      ([basis, old, authorized, measured].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem dimension_call : dimensionCall compiled.module := by
  intro env store basis old authorized measured
  have h := compiled.dimension.pure env store (basis, old, authorized, measured)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def safetyAreaCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage : UInt64),
    let out := safetyArea cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage
    Runs false env mod 11 store
      ([cleared, graded, freeOfHazards, drained, snowEquipment, fireEquipment,
      occasionalPassage].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem safetyArea_call : safetyAreaCall compiled.module := by
  intro env store cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage
  have h := compiled.safetyArea.pure env store (cleared, graded, freeOfHazards, drained,
      snowEquipment, fireEquipment, occasionalPassage)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def fixtureCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (necessary mounting low point : UInt64),
    let out := fixture necessary mounting low point
    Runs false env mod 12 store
      ([necessary, mounting, low, point].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem fixture_call : fixtureCall compiled.module := by
  intro env store necessary mounting low point
  have h := compiled.fixture.pure env store (necessary, mounting, low, point)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def markingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized minima centerline edges holds ils : UInt64),
    let out := marking authorized minima centerline edges holds ils
    Runs false env mod 13 store
      ([authorized, minima, centerline, edges, holds, ils].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem marking_call : markingCall compiled.module := by
  intro env store authorized minima centerline edges holds ils
  have h := compiled.marking.pure env store (authorized, minima, centerline, edges, holds, ils)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def signsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized routes holds ils : UInt64),
    let out := signs authorized routes holds ils
    Runs false env mod 14 store
      ([authorized, routes, holds, ils].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem signs_call : signsCall compiled.module := by
  intro env store authorized routes holds ils
  have h := compiled.signs.pure env store (authorized, routes, holds, ils)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def signLightCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (category route exception internal : UInt64),
    let out := signLight category route exception internal
    Runs false env mod 15 store
      ([category, route, exception, internal].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem signLight_call : signLightCall compiled.module := by
  intro env store category route exception internal
  have h := compiled.signLight.pure env store (category, route, exception, internal)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def illuminationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night belowVFR alaska visible depression system : UInt64),
    let out := illumination night belowVFR alaska visible depression system
    Runs false env mod 16 store
      ([night, belowVFR, alaska, visible, depression, system].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem illumination_call : illuminationCall compiled.module := by
  intro env store night belowVFR alaska visible depression system
  have h := compiled.illumination.pure env store (night, belowVFR, alaska, visible, depression, system)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def taxiLightsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (centerLights centerReflectors edgeLights edgeReflectors : UInt64),
    let out := taxiLights centerLights centerReflectors edgeLights edgeReflectors
    Runs false env mod 17 store
      ([centerLights, centerReflectors, edgeLights, edgeReflectors].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxiLights_call : taxiLightsCall compiled.module := by
  intro env store centerLights centerReflectors edgeLights edgeReflectors
  have h := compiled.taxiLights.pure env store (centerLights, centerReflectors, edgeLights, edgeReflectors)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lightsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized runway taxiway beacon approach outside obstructions : UInt64),
    let out := lights authorized runway taxiway beacon approach outside obstructions
    Runs false env mod 18 store
      ([authorized, runway, taxiway, beacon, approach, outside,
      obstructions].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lights_call : lightsCall compiled.module := by
  intro env store authorized runway taxiway beacon approach outside obstructions
  have h := compiled.lights.pure env store (authorized, runway, taxiway, beacon, approach,
      outside, obstructions)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def upkeepCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (corrected unobscured visible accurate : UInt64),
    let out := upkeep corrected unobscured visible accurate
    Runs false env mod 19 store
      ([corrected, unobscured, visible, accurate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem upkeep_call : upkeepCall compiled.module := by
  intro env store corrected unobscured visible accurate
  have h := compiled.upkeep.pure env store (corrected, unobscured, visible, accurate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def interferenceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (protectATC protectAircraft : UInt64),
    let out := interference protectATC protectAircraft
    Runs false env mod 20 store
      ([protectATC, protectAircraft].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem interference_call : interferenceCall compiled.module := by
  intro env store protectATC protectAircraft
  have h := compiled.interference.pure env store (protectATC, protectAircraft)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "care", 2), (0, "edge", 3), (0, "hole", 4),
      (0, "paving", 5), (0, "material", 6), (0, "slope", 7), (0, "unpaved", 8),
      (0, "depression", 9), (0, "dimension", 10), (0, "safetyArea", 11), (0, "fixture", 12),
      (0, "marking", 13), (0, "signs", 14), (0, "signLight", 15), (0, "illumination", 16),
      (0, "taxiLights", 17), (0, "lights", 18), (0, "upkeep", 19), (0, "interference", 20),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "care" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "edge" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "hole" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "paving" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "material" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "slope" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "unpaved" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "depression" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "dimension" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "safetyArea" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "fixture" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "marking" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "signs" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "signLight" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "illumination" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "taxiLights" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lights" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "upkeep" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "interference" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    careCall mod ∧ edgeCall mod ∧ holeCall mod ∧ pavingCall mod ∧ materialCall mod ∧
      slopeCall mod ∧ unpavedCall mod ∧ depressionCall mod ∧ dimensionCall mod ∧
      safetyAreaCall mod ∧ fixtureCall mod ∧ markingCall mod ∧ signsCall mod ∧
      signLightCall mod ∧ illuminationCall mod ∧ taxiLightsCall mod ∧ lightsCall mod ∧
      upkeepCall mod ∧ interferenceCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, compiled.validity.shape.start,
    compiled.initial, care_call, edge_call, hole_call, paving_call, material_call, slope_call,
      unpaved_call, depression_call, dimension_call, safetyArea_call, fixture_call,
      marking_call, signs_call, signLight_call, illumination_call, taxiLights_call, lights_call,
      upkeep_call, interference_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (approved maintained promptRepair : UInt64),
      Runs false env m 2 store
        ([approved, maintained, promptRepair].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ promptRepair ≤ 1)
      (Care (approved = 1) (maintained = 1) (promptRepair = 1)) r)) ∧
    (∀ (difference : UInt64),
      Runs false env m 3 store
        ([difference].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (difference ≤ 4294967295)
      (Edge difference.toNat) r)) ∧
    (∀ (depth angle diameter : UInt64),
      Runs false env m 4 store
        ([depth, angle, diameter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (angle ≤ 90000)
      (Hole depth.toNat angle.toNat diameter.toNat) r)) ∧
    (∀ (controlSafe noLooseMaterial drained noHazardousPonding : UInt64),
      Runs false env m 5 store
        ([controlSafe, noLooseMaterial, drained, noHazardousPonding].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (controlSafe ≤ 1 ∧ noLooseMaterial ≤ 1 ∧ drained ≤ 1 ∧ noHazardousPonding ≤ 1)
      (Paving (controlSafe = 1) (noLooseMaterial = 1) (drained = 1) (noHazardousPonding = 1)) r)) ∧
    (∀ (winter contaminant prompt practicable solvent soon directions : UInt64),
      Runs false env m 6 store
        ([winter, contaminant, prompt, practicable, solvent, soon, directions].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (winter ≤ 1 ∧ contaminant ≤ 1 ∧ prompt ≤ 1 ∧ practicable ≤ 1 ∧ solvent ≤ 1 ∧
              soon ≤ 1 ∧ directions ≤ 1)
      (Material (winter = 1) (contaminant = 1) (prompt = 1) (practicable = 1) (solvent = 1)
              (soon = 1) (directions = 1)) r)) ∧
    (∀ (horizontal descent : UInt64),
      Runs false env m 7 store
        ([horizontal, descent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (descent ≤ 4294967295)
      (Slope horizontal.toNat descent.toNat) r)) ∧
    (∀ (drainage compacted stable removal : UInt64),
      Runs false env m 8 store
        ([drainage, compacted, stable, removal].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (drainage ≤ 1 ∧ compacted ≤ 1 ∧ stable ≤ 1 ∧ removal ≤ 1)
      (Unpaved (drainage = 1) (compacted = 1) (stable = 1) (removal = 1)) r)) ∧
    (∀ (depth directional damage : UInt64),
      Runs false env m 9 store
        ([depth, directional, damage].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (directional ≤ 1 ∧ damage ≤ 1)
      (Depression depth.toNat (directional = 1) (damage = 1)) r)) ∧
    (∀ (basis old authorized measured : UInt64),
      Runs false env m 10 store
        ([basis, old, authorized, measured].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ basis ∧ basis ≤ 2)
      (Dimension basis.toNat old.toNat authorized.toNat measured.toNat) r)) ∧
    (∀ (cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage : UInt64),
      Runs false env m 11 store
        ([cleared, graded, freeOfHazards, drained, snowEquipment, fireEquipment,
      occasionalPassage].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (cleared ≤ 1 ∧ graded ≤ 1 ∧ freeOfHazards ≤ 1 ∧ drained ≤ 1 ∧ snowEquipment ≤ 1
              ∧ fireEquipment ≤ 1 ∧ occasionalPassage ≤ 1)
      (SafetyArea (cleared = 1) (graded = 1) (freeOfHazards = 1) (drained = 1) (snowEquipment =
              1) (fireEquipment = 1) (occasionalPassage = 1)) r)) ∧
    (∀ (necessary mounting low point : UInt64),
      Runs false env m 12 store
        ([necessary, mounting, low, point].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (necessary ≤ 1 ∧ mounting ≤ 1 ∧ low ≤ 1)
      (Fixture (necessary = 1) (mounting = 1) (low = 1) point.toNat) r)) ∧
    (∀ (authorized minima centerline edges holds ils : UInt64),
      Runs false env m 13 store
        ([authorized, minima, centerline, edges, holds, ils].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ minima ≤ 1 ∧ centerline ≤ 1 ∧ edges ≤ 1 ∧ holds ≤ 1 ∧ ils ≤
              1)
      (Marking (authorized = 1) (minima = 1) (centerline = 1) (edges = 1) (holds = 1) (ils = 1))
              r)) ∧
    (∀ (authorized routes holds ils : UInt64),
      Runs false env m 14 store
        ([authorized, routes, holds, ils].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ routes ≤ 1 ∧ holds ≤ 1 ∧ ils ≤ 1)
      (Signs (authorized = 1) (routes = 1) (holds = 1) (ils = 1)) r)) ∧
    (∀ (category route exception internal : UInt64),
      Runs false env m 15 store
        ([category, route, exception, internal].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ category ∧ category ≤ 4 ∧ route ≤ 1 ∧ exception ≤ 1 ∧ internal ≤ 1)
      (SignLight category.toNat (route = 1) (exception = 1) (internal = 1)) r)) ∧
    (∀ (night belowVFR alaska visible depression system : UInt64),
      Runs false env m 16 store
        ([night, belowVFR, alaska, visible, depression, system].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ belowVFR ≤ 1 ∧ alaska ≤ 1 ∧ visible ≤ 1 ∧ depression ≤ 90000 ∧
              system ≤ 1)
      (Illumination (night = 1) (belowVFR = 1) (alaska = 1) (visible = 1) depression.toNat
              (system = 1)) r)) ∧
    (∀ (centerLights centerReflectors edgeLights edgeReflectors : UInt64),
      Runs false env m 17 store
        ([centerLights, centerReflectors, edgeLights, edgeReflectors].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (centerLights ≤ 1 ∧ centerReflectors ≤ 1 ∧ edgeLights ≤ 1 ∧ edgeReflectors ≤ 1)
      (TaxiLights (centerLights = 1) (centerReflectors = 1) (edgeLights = 1) (edgeReflectors =
              1)) r)) ∧
    (∀ (authorized runway taxiway beacon approach outside obstructions : UInt64),
      Runs false env m 18 store
        ([authorized, runway, taxiway, beacon, approach, outside, obstructions].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ runway ≤ 1 ∧ taxiway ≤ 1 ∧ beacon ≤ 1 ∧ approach ≤ 1 ∧
              outside ≤ 1 ∧ obstructions ≤ 1)
      (Lights (authorized = 1) (runway = 1) (taxiway = 1) (beacon = 1) (approach = 1) (outside =
              1) (obstructions = 1)) r)) ∧
    (∀ (corrected unobscured visible accurate : UInt64),
      Runs false env m 19 store
        ([corrected, unobscured, visible, accurate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (corrected ≤ 1 ∧ unobscured ≤ 1 ∧ visible ≤ 1 ∧ accurate ≤ 1)
      (Upkeep (corrected = 1) (unobscured = 1) (visible = 1) (accurate = 1)) r)) ∧
    (∀ (protectATC protectAircraft : UInt64),
      Runs false env m 20 store
        ([protectATC, protectAircraft].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (protectATC ≤ 1 ∧ protectAircraft ≤ 1)
      (Interference (protectATC = 1) (protectAircraft = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro approved maintained promptRepair
    exact (care_call env store approved maintained promptRepair).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, care approved maintained promptRepair, hv,
        care_exact approved maintained promptRepair⟩
  · intro difference
    exact (edge_call env store difference).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, edge difference, hv,
        edge_exact difference⟩
  · intro depth angle diameter
    exact (hole_call env store depth angle diameter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, hole depth angle diameter, hv,
        hole_exact depth angle diameter⟩
  · intro controlSafe noLooseMaterial drained noHazardousPonding
    exact (paving_call env store controlSafe noLooseMaterial drained noHazardousPonding).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, paving controlSafe noLooseMaterial drained noHazardousPonding, hv,
        paving_exact controlSafe noLooseMaterial drained noHazardousPonding⟩
  · intro winter contaminant prompt practicable solvent soon directions
    exact (material_call env store winter contaminant prompt practicable solvent soon directions).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, material winter contaminant prompt practicable solvent soon directions, hv,
        material_exact winter contaminant prompt practicable solvent soon directions⟩
  · intro horizontal descent
    exact (slope_call env store horizontal descent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, slope horizontal descent, hv,
        slope_exact horizontal descent⟩
  · intro drainage compacted stable removal
    exact (unpaved_call env store drainage compacted stable removal).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, unpaved drainage compacted stable removal, hv,
        unpaved_exact drainage compacted stable removal⟩
  · intro depth directional damage
    exact (depression_call env store depth directional damage).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, depression depth directional damage, hv,
        depression_exact depth directional damage⟩
  · intro basis old authorized measured
    exact (dimension_call env store basis old authorized measured).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, dimension basis old authorized measured, hv,
        dimension_exact basis old authorized measured⟩
  · intro cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage
    exact (safetyArea_call env store cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      safetyArea cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage,
      hv,
        safetyArea_exact cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage⟩
  · intro necessary mounting low point
    exact (fixture_call env store necessary mounting low point).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, fixture necessary mounting low point, hv,
        fixture_exact necessary mounting low point⟩
  · intro authorized minima centerline edges holds ils
    exact (marking_call env store authorized minima centerline edges holds ils).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, marking authorized minima centerline edges holds ils, hv,
        marking_exact authorized minima centerline edges holds ils⟩
  · intro authorized routes holds ils
    exact (signs_call env store authorized routes holds ils).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, signs authorized routes holds ils, hv,
        signs_exact authorized routes holds ils⟩
  · intro category route exception internal
    exact (signLight_call env store category route exception internal).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, signLight category route exception internal, hv,
        signLight_exact category route exception internal⟩
  · intro night belowVFR alaska visible depression system
    exact (illumination_call env store night belowVFR alaska visible depression system).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, illumination night belowVFR alaska visible depression system, hv,
        illumination_exact night belowVFR alaska visible depression system⟩
  · intro centerLights centerReflectors edgeLights edgeReflectors
    exact (taxiLights_call env store centerLights centerReflectors edgeLights edgeReflectors).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, taxiLights centerLights centerReflectors edgeLights edgeReflectors, hv,
        taxiLights_exact centerLights centerReflectors edgeLights edgeReflectors⟩
  · intro authorized runway taxiway beacon approach outside obstructions
    exact (lights_call env store authorized runway taxiway beacon approach outside obstructions).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lights authorized runway taxiway beacon approach outside obstructions, hv,
        lights_exact authorized runway taxiway beacon approach outside obstructions⟩
  · intro corrected unobscured visible accurate
    exact (upkeep_call env store corrected unobscured visible accurate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, upkeep corrected unobscured visible accurate, hv,
        upkeep_exact corrected unobscured visible accurate⟩
  · intro protectATC protectAircraft
    exact (interference_call env store protectATC protectAircraft).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, interference protectATC protectAircraft, hv,
        interference_exact protectATC protectAircraft⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Facilities
