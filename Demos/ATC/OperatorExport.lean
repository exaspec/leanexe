module

public import Demos.ATC.OperatorVerified
public import Verified.Call
public import Demos.ATC.OperatorProof

@[expose] public section

namespace Demos.ATC.Operator

open Wasm LeanExe.Pipeline


def staffingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized sufficient qualified resources : UInt64),
    let out := staffing authorized sufficient qualified resources
    Runs false env mod 2 store
      ([authorized, sufficient, qualified, resources].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem staffing_call : staffingCall compiled.module := by
  intro env store authorized sufficient qualified resources
  have h := compiled.staffing.pure env store (authorized, sufficient, qualified, resources)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trainingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (beforeFirst gap : UInt64),
    let out := training beforeFirst gap
    Runs false env mod 3 store
      ([beforeFirst, gap].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem training_call : trainingCall compiled.module := by
  intro env store beforeFirst gap
  have h := compiled.training.pure env store (beforeFirst, gap)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def curriculumCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (familiarization areaProcedures communications manualDuties otherSubjects : UInt64),
    let out := curriculum familiarization areaProcedures communications manualDuties otherSubjects
    Runs false env mod 4 store
      ([familiarization, areaProcedures, communications, manualDuties,
      otherSubjects].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem curriculum_call : curriculumCall compiled.module := by
  intro env store familiarization areaProcedures communications manualDuties otherSubjects
  have h := compiled.curriculum.pure env store (familiarization, areaProcedures, communications,
      manualDuties, otherSubjects)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def communicationsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (towerRadio advisoryFrequency unsafeReport : UInt64),
    let out := communications towerRadio advisoryFrequency unsafeReport
    Runs false env mod 5 store
      ([towerRadio, advisoryFrequency, unsafeReport].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem communications_call : communicationsCall compiled.module := by
  intro env store towerRadio advisoryFrequency unsafeReport
  have h := compiled.communications.pure env store (towerRadio, advisoryFrequency, unsafeReport)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def specialtiesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (rescue fuels inspections vehicles wildlife reporting safetySystem : UInt64),
    let out := specialties rescue fuels inspections vehicles wildlife reporting safetySystem
    Runs false env mod 6 store
      ([rescue, fuels, inspections, vehicles, wildlife, reporting,
      safetySystem].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem specialties_call : specialtiesCall compiled.module := by
  intro env store rescue fuels inspections vehicles wildlife reporting safetySystem
  have h := compiled.specialties.pure env store (rescue, fuels, inspections, vehicles, wildlife,
      reporting, safetySystem)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trainingRecordCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (dated described kept throughNow : UInt64),
    let out := trainingRecord dated described kept throughNow
    Runs false env mod 7 store
      ([dated, described, kept, throughNow].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem trainingRecord_call : trainingRecordCall compiled.module := by
  intro env store dated described kept throughNow
  have h := compiled.trainingRecord.pure env store (dated, described, kept, throughNow)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def delegationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized manualAssignment sufficientRecords : UInt64),
    let out := delegation authorized manualAssignment sufficientRecords
    Runs false env mod 8 store
      ([authorized, manualAssignment, sufficientRecords].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem delegation_call : delegationCall compiled.module := by
  intro env store authorized manualAssignment sufficientRecords
  have h := compiled.delegation.pure env store (authorized, manualAssignment, sufficientRecords)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def mainConeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approved maintained visible night lighted : UInt64),
    let out := mainCone approved maintained visible night lighted
    Runs false env mod 9 store
      ([approved, maintained, visible, night, lighted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem mainCone_call : mainConeCall compiled.module := by
  intro env store approved maintained visible night lighted
  have h := compiled.mainCone.pure env store (approved, maintained, visible, night, lighted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def supplementCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approved maintained atEnd onFinal beforeTakeoff night lighted : UInt64),
    let out := supplement approved maintained atEnd onFinal beforeTakeoff night lighted
    Runs false env mod 10 store
      ([approved, maintained, atEnd, onFinal, beforeTakeoff, night,
      lighted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem supplement_call : supplementCall compiled.module := by
  intro env store approved maintained atEnd onFinal beforeTakeoff night lighted
  have h := compiled.supplement.pure env store (approved, maintained, atEnd, onFinal,
      beforeTakeoff, night, lighted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def patternMarkersCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (servesUntowered rightTraffic approved maintained aroundCone circle strip pattern : UInt64),
    let out := patternMarkers servesUntowered rightTraffic approved maintained aroundCone circle strip pattern
    Runs false env mod 11 store
      ([servesUntowered, rightTraffic, approved, maintained, aroundCone, circle, strip,
      pattern].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem patternMarkers_call : patternMarkersCall compiled.module := by
  intro env store servesUntowered rightTraffic approved maintained aroundCone circle strip pattern
  have h := compiled.patternMarkers.pure env store (servesUntowered, rightTraffic, approved,
      maintained, aroundCone, circle, strip, pattern)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "staffing", 2), (0, "training", 3),
      (0, "curriculum", 4), (0, "communications", 5), (0, "specialties", 6),
      (0, "trainingRecord", 7), (0, "delegation", 8), (0, "mainCone", 9), (0, "supplement", 10),
      (0, "patternMarkers", 11),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "staffing" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "training" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "curriculum" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "communications" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "specialties" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "trainingRecord" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "delegation" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "mainCone" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "supplement" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "patternMarkers" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    staffingCall mod ∧ trainingCall mod ∧ curriculumCall mod ∧ communicationsCall mod ∧
      specialtiesCall mod ∧ trainingRecordCall mod ∧ delegationCall mod ∧ mainConeCall mod ∧
      supplementCall mod ∧ patternMarkersCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, staffing_call, training_call, curriculum_call, communications_call,
      specialties_call, trainingRecord_call, delegation_call, mainCone_call, supplement_call,
      patternMarkers_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (authorized sufficient qualified resources : UInt64),
      Runs false env m 2 store
        ([authorized, sufficient, qualified, resources].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ sufficient ≤ 1 ∧ qualified ≤ 1 ∧ resources ≤ 1)
      (Staffing (authorized = 1) (sufficient = 1) (qualified = 1) (resources = 1)) r)) ∧
    (∀ (beforeFirst gap : UInt64),
      Runs false env m 3 store
        ([beforeFirst, gap].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (beforeFirst ≤ 1)
      (Training (beforeFirst = 1) gap.toNat) r)) ∧
    (∀ (familiarization areaProcedures communications manualDuties otherSubjects : UInt64),
      Runs false env m 4 store
        ([familiarization, areaProcedures, communications, manualDuties,
      otherSubjects].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (familiarization ≤ 1 ∧ areaProcedures ≤ 1 ∧ communications ≤ 1 ∧ manualDuties ≤
              1 ∧ otherSubjects ≤ 1)
      (Curriculum (familiarization = 1) (areaProcedures = 1) (communications = 1) (manualDuties
              = 1) (otherSubjects = 1)) r)) ∧
    (∀ (towerRadio advisoryFrequency unsafeReport : UInt64),
      Runs false env m 5 store
        ([towerRadio, advisoryFrequency, unsafeReport].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (towerRadio ≤ 1 ∧ advisoryFrequency ≤ 1 ∧ unsafeReport ≤ 1)
      (Communications (towerRadio = 1) (advisoryFrequency = 1) (unsafeReport = 1)) r)) ∧
    (∀ (rescue fuels inspections vehicles wildlife reporting safetySystem : UInt64),
      Runs false env m 6 store
        ([rescue, fuels, inspections, vehicles, wildlife, reporting, safetySystem].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (rescue ≤ 1 ∧ fuels ≤ 1 ∧ inspections ≤ 1 ∧ vehicles ≤ 1 ∧ wildlife ≤ 1 ∧
              reporting ≤ 1 ∧ safetySystem ≤ 1)
      (Specialties (rescue = 1) (fuels = 1) (inspections = 1) (vehicles = 1) (wildlife = 1)
              (reporting = 1) (safetySystem = 1)) r)) ∧
    (∀ (dated described kept throughNow : UInt64),
      Runs false env m 7 store
        ([dated, described, kept, throughNow].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (dated ≤ 1 ∧ described ≤ 1 ∧ throughNow ≤ 1)
      (TrainingRecord (dated = 1) (described = 1) kept.toNat (throughNow = 1)) r)) ∧
    (∀ (authorized manualAssignment sufficientRecords : UInt64),
      Runs false env m 8 store
        ([authorized, manualAssignment, sufficientRecords].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ manualAssignment ≤ 1 ∧ sufficientRecords ≤ 1)
      (Delegation (authorized = 1) (manualAssignment = 1) (sufficientRecords = 1)) r)) ∧
    (∀ (approved maintained visible night lighted : UInt64),
      Runs false env m 9 store
        ([approved, maintained, visible, night, lighted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ visible ≤ 1 ∧ night ≤ 1 ∧ lighted ≤ 1)
      (MainCone (approved = 1) (maintained = 1) (visible = 1) (night = 1) (lighted = 1)) r)) ∧
    (∀ (approved maintained atEnd onFinal beforeTakeoff night lighted : UInt64),
      Runs false env m 10 store
        ([approved, maintained, atEnd, onFinal, beforeTakeoff, night, lighted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ atEnd ≤ 1 ∧ onFinal ≤ 1 ∧ beforeTakeoff ≤ 1 ∧
              night ≤ 1 ∧ lighted ≤ 1)
      (Supplement (approved = 1) (maintained = 1) (atEnd = 1) (onFinal = 1) (beforeTakeoff = 1)
              (night = 1) (lighted = 1)) r)) ∧
    (∀ (servesUntowered rightTraffic approved maintained aroundCone circle strip pattern : UInt64),
      Runs false env m 11 store
        ([servesUntowered, rightTraffic, approved, maintained, aroundCone, circle, strip,
      pattern].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (servesUntowered ≤ 1 ∧ rightTraffic ≤ 1 ∧ approved ≤ 1 ∧ maintained ≤ 1 ∧
              aroundCone ≤ 1 ∧ circle ≤ 1 ∧ strip ≤ 1 ∧ pattern ≤ 1)
      (PatternMarkers (servesUntowered = 1) (rightTraffic = 1) (approved = 1) (maintained = 1)
              (aroundCone = 1) (circle = 1) (strip = 1) (pattern = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro authorized sufficient qualified resources
    exact (staffing_call env store authorized sufficient qualified resources).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, staffing authorized sufficient qualified resources, hv,
        staffing_exact authorized sufficient qualified resources⟩
  · intro beforeFirst gap
    exact (training_call env store beforeFirst gap).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, training beforeFirst gap, hv,
        training_exact beforeFirst gap⟩
  · intro familiarization areaProcedures communications manualDuties otherSubjects
    exact (curriculum_call env store familiarization areaProcedures communications manualDuties otherSubjects).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      curriculum familiarization areaProcedures communications manualDuties otherSubjects, hv,
        curriculum_exact familiarization areaProcedures communications manualDuties otherSubjects⟩
  · intro towerRadio advisoryFrequency unsafeReport
    exact (communications_call env store towerRadio advisoryFrequency unsafeReport).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, communications towerRadio advisoryFrequency unsafeReport, hv,
        communications_exact towerRadio advisoryFrequency unsafeReport⟩
  · intro rescue fuels inspections vehicles wildlife reporting safetySystem
    exact (specialties_call env store rescue fuels inspections vehicles wildlife reporting safetySystem).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      specialties rescue fuels inspections vehicles wildlife reporting safetySystem, hv,
        specialties_exact rescue fuels inspections vehicles wildlife reporting safetySystem⟩
  · intro dated described kept throughNow
    exact (trainingRecord_call env store dated described kept throughNow).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, trainingRecord dated described kept throughNow, hv,
        trainingRecord_exact dated described kept throughNow⟩
  · intro authorized manualAssignment sufficientRecords
    exact (delegation_call env store authorized manualAssignment sufficientRecords).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, delegation authorized manualAssignment sufficientRecords, hv,
        delegation_exact authorized manualAssignment sufficientRecords⟩
  · intro approved maintained visible night lighted
    exact (mainCone_call env store approved maintained visible night lighted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, mainCone approved maintained visible night lighted, hv,
        mainCone_exact approved maintained visible night lighted⟩
  · intro approved maintained atEnd onFinal beforeTakeoff night lighted
    exact (supplement_call env store approved maintained atEnd onFinal beforeTakeoff night lighted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, supplement approved maintained atEnd onFinal beforeTakeoff night lighted, hv,
        supplement_exact approved maintained atEnd onFinal beforeTakeoff night lighted⟩
  · intro servesUntowered rightTraffic approved maintained aroundCone circle strip pattern
    exact (patternMarkers_call env store servesUntowered rightTraffic approved maintained aroundCone circle strip pattern).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      patternMarkers servesUntowered rightTraffic approved maintained aroundCone circle strip pattern,
      hv,
        patternMarkers_exact servesUntowered rightTraffic approved maintained aroundCone circle strip pattern⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Operator
