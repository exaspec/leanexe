module

public import Demos.ATC.IcingVerified
public import Verified.Call
public import Demos.ATC.IcingProof

@[expose] public section

namespace Demos.ATC.Icing

open Wasm LeanExe.Pipeline


def hazardCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (domesticFlag pilotAdverse dispatcherAdverse : UInt64),
    let out := hazard domesticFlag pilotAdverse dispatcherAdverse
    Runs false env mod 2 store
      ([domesticFlag, pilotAdverse, dispatcherAdverse].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem hazard_call : hazardCall compiled.module := by
  intro env store domesticFlag pilotAdverse dispatcherAdverse
  have h := compiled.hazard.pure env store (domesticFlag, pilotAdverse, dispatcherAdverse)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def adheringCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (other tankFrost authorized : UInt64),
    let out := adhering other tankFrost authorized
    Runs false env mod 3 store
      ([other, tankFrost, authorized].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem adhering_call : adheringCall compiled.module := by
  intro env store other tankFrost authorized
  have h := compiled.adhering.pure env store (other, tankFrost, authorized)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def routeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (expected usesProgram opsApproval compliant outsideClause : UInt64),
    let out := route expected usesProgram opsApproval compliant outsideClause
    Runs false env mod 4 store
      ([expected, usesProgram, opsApproval, compliant, outsideClause].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem route_call : routeCall compiled.module := by
  intro env store expected usesProgram opsApproval compliant outsideClause
  have h := compiled.route.pure env store (expected, usesProgram, opsApproval, compliant, outsideClause)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def programCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (criteria responsible activation duties timetable support adjustments options treatment regular contamination : UInt64),
    let out := program criteria responsible activation duties timetable support adjustments options treatment regular contamination
    Runs false env mod 5 store
      ([criteria, responsible, activation, duties, timetable, support, adjustments, options,
      treatment, regular, contamination].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem program_call : programCall compiled.module := by
  intro env store criteria responsible activation duties timetable support adjustments options treatment regular contamination
  have h := compiled.program.pure env store (criteria, responsible, activation, duties,
      timetable, support, adjustments, options, treatment, regular, contamination)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def personnelCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (flightCrew initial annual qualified times procedures communications effects fluids preflight recognition : UInt64),
    let out := personnel flightCrew initial annual qualified times procedures communications effects fluids preflight recognition
    Runs false env mod 6 store
      ([flightCrew, initial, annual, qualified, times, procedures, communications, effects,
      fluids, preflight, recognition].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem personnel_call : personnelCall compiled.module := by
  intro env store flightCrew initial annual qualified times procedures communications effects fluids preflight recognition
  have h := compiled.personnel.pure env store (flightCrew, initial, annual, qualified, times,
      procedures, communications, effects, fluids, preflight, recognition)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ordinaryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (wings representative forContaminants withinTime effective : UInt64),
    let out := ordinary wings representative forContaminants withinTime effective
    Runs false env mod 7 store
      ([wings, representative, forContaminants, withinTime, effective].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ordinary_call : ordinaryCall compiled.module := by
  intro env store wings representative forContaminants withinTime effective
  have h := compiled.ordinary.pure env store (wings, representative, forContaminants, withinTime, effective)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inspectionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (usesProgram preceding age outside permittedInside complete clean : UInt64),
    let out := inspection usesProgram preceding age outside permittedInside complete clean
    Runs false env mod 8 store
      ([usesProgram, preceding, age, outside, permittedInside, complete,
      clean].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inspection_call : inspectionCall compiled.module := by
  intro env store usesProgram preceding age outside permittedInside complete clean
  have h := compiled.inspection.pure env store (usesProgram, preceding, age, outside,
      permittedInside, complete, clean)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def maximumCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime : UInt64),
    let out := maximum elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime
    Runs false env mod 9 store
      ([elapsed, limit, inspected, approvedAlternate, clearAlternate, treatedAgain,
      newTime].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem maximum_call : maximumCall compiled.module := by
  intro env store elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime
  have h := compiled.maximum.pure env store (elapsed, limit, inspected, approvedAlternate,
      clearAlternate, treatedAgain, newTime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "hazard", 2), (0, "adhering", 3), (0, "route", 4),
      (0, "program", 5), (0, "personnel", 6), (0, "ordinary", 7), (0, "inspection", 8),
      (0, "maximum", 9),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "hazard" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "adhering" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "route" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "program" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 11 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "personnel" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 11 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ordinary" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inspection" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "maximum" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    hazardCall mod ∧ adheringCall mod ∧ routeCall mod ∧ programCall mod ∧ personnelCall mod ∧
      ordinaryCall mod ∧ inspectionCall mod ∧ maximumCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, compiled.validity.shape.start,
    compiled.initial, hazard_call, adhering_call, route_call, program_call, personnel_call,
      ordinary_call, inspection_call, maximum_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (domesticFlag pilotAdverse dispatcherAdverse : UInt64),
      Runs false env m 2 store
        ([domesticFlag, pilotAdverse, dispatcherAdverse].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (domesticFlag ≤ 1 ∧ pilotAdverse ≤ 1 ∧ dispatcherAdverse ≤ 1)
      (Hazard (domesticFlag = 1) (pilotAdverse = 1) (dispatcherAdverse = 1)) r)) ∧
    (∀ (other tankFrost authorized : UInt64),
      Runs false env m 3 store
        ([other, tankFrost, authorized].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (other ≤ 1 ∧ tankFrost ≤ 1 ∧ authorized ≤ 1)
      (Adhering (other = 1) (tankFrost = 1) (authorized = 1)) r)) ∧
    (∀ (expected usesProgram opsApproval compliant outsideClause : UInt64),
      Runs false env m 4 store
        ([expected, usesProgram, opsApproval, compliant, outsideClause].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (expected ≤ 1 ∧ usesProgram ≤ 1 ∧ opsApproval ≤ 1 ∧ compliant ≤ 1 ∧
              outsideClause ≤ 1)
      (Route (expected = 1) (usesProgram = 1) (opsApproval = 1) (compliant = 1) (outsideClause =
              1)) r)) ∧
    (∀ (criteria responsible activation duties timetable support adjustments options treatment regular contamination : UInt64),
      Runs false env m 5 store
        ([criteria, responsible, activation, duties, timetable, support, adjustments, options,
      treatment, regular, contamination].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (criteria ≤ 1 ∧ responsible ≤ 1 ∧ activation ≤ 1 ∧ duties ≤ 1 ∧ timetable ≤ 1 ∧
              support ≤ 1 ∧ adjustments ≤ 1 ∧ options ≤ 1 ∧ treatment ≤ 1 ∧ regular ≤ 1 ∧
              contamination ≤ 1)
      (Program (criteria = 1) (responsible = 1) (activation = 1) (duties = 1) (timetable = 1)
              (support = 1) (adjustments = 1) (options = 1) (treatment = 1) (regular = 1)
              (contamination = 1)) r)) ∧
    (∀ (flightCrew initial annual qualified times procedures communications effects fluids preflight recognition : UInt64),
      Runs false env m 6 store
        ([flightCrew, initial, annual, qualified, times, procedures, communications, effects,
      fluids, preflight, recognition].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (flightCrew ≤ 1 ∧ initial ≤ 1 ∧ annual ≤ 1 ∧ qualified ≤ 1 ∧ times ≤ 1 ∧
              procedures ≤ 1 ∧ communications ≤ 1 ∧ effects ≤ 1 ∧ fluids ≤ 1 ∧ preflight ≤ 1 ∧
              recognition ≤ 1)
      (Personnel (flightCrew = 1) (initial = 1) (annual = 1) (qualified = 1) (times = 1)
              (procedures = 1) (communications = 1) (effects = 1) (fluids = 1) (preflight = 1)
              (recognition = 1)) r)) ∧
    (∀ (wings representative forContaminants withinTime effective : UInt64),
      Runs false env m 7 store
        ([wings, representative, forContaminants, withinTime, effective].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (wings ≤ 1 ∧ representative ≤ 1 ∧ forContaminants ≤ 1 ∧ withinTime ≤ 1 ∧
              effective ≤ 1)
      (Ordinary (wings = 1) (representative = 1) (forContaminants = 1) (withinTime = 1)
              (effective = 1)) r)) ∧
    (∀ (usesProgram preceding age outside permittedInside complete clean : UInt64),
      Runs false env m 8 store
        ([usesProgram, preceding, age, outside, permittedInside, complete, clean].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (usesProgram ≤ 1 ∧ preceding ≤ 1 ∧ outside ≤ 1 ∧ permittedInside ≤ 1 ∧ complete
              ≤ 1 ∧ clean ≤ 1)
      (Inspection (usesProgram = 1) (preceding = 1) age.toNat (outside = 1) (permittedInside =
              1) (complete = 1) (clean = 1)) r)) ∧
    (∀ (elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime : UInt64),
      Runs false env m 9 store
        ([elapsed, limit, inspected, approvedAlternate, clearAlternate, treatedAgain,
      newTime].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (inspected ≤ 1 ∧ approvedAlternate ≤ 1 ∧ clearAlternate ≤ 1 ∧ treatedAgain ≤ 1
              ∧ newTime ≤ 1)
      (Maximum elapsed.toNat limit.toNat (inspected = 1) (approvedAlternate = 1) (clearAlternate
              = 1) (treatedAgain = 1) (newTime = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro domesticFlag pilotAdverse dispatcherAdverse
    exact (hazard_call env store domesticFlag pilotAdverse dispatcherAdverse).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, hazard domesticFlag pilotAdverse dispatcherAdverse, hv,
        hazard_exact domesticFlag pilotAdverse dispatcherAdverse⟩
  · intro other tankFrost authorized
    exact (adhering_call env store other tankFrost authorized).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, adhering other tankFrost authorized, hv,
        adhering_exact other tankFrost authorized⟩
  · intro expected usesProgram opsApproval compliant outsideClause
    exact (route_call env store expected usesProgram opsApproval compliant outsideClause).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, route expected usesProgram opsApproval compliant outsideClause, hv,
        route_exact expected usesProgram opsApproval compliant outsideClause⟩
  · intro criteria responsible activation duties timetable support adjustments options treatment regular contamination
    exact (program_call env store criteria responsible activation duties timetable support adjustments options treatment regular contamination).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      program criteria responsible activation duties timetable support adjustments options treatment regular contamination,
      hv,
        program_exact criteria responsible activation duties timetable support adjustments options treatment regular contamination⟩
  · intro flightCrew initial annual qualified times procedures communications effects fluids preflight recognition
    exact (personnel_call env store flightCrew initial annual qualified times procedures communications effects fluids preflight recognition).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      personnel flightCrew initial annual qualified times procedures communications effects fluids preflight recognition,
      hv,
        personnel_exact flightCrew initial annual qualified times procedures communications effects fluids preflight recognition⟩
  · intro wings representative forContaminants withinTime effective
    exact (ordinary_call env store wings representative forContaminants withinTime effective).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ordinary wings representative forContaminants withinTime effective, hv,
        ordinary_exact wings representative forContaminants withinTime effective⟩
  · intro usesProgram preceding age outside permittedInside complete clean
    exact (inspection_call env store usesProgram preceding age outside permittedInside complete clean).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      inspection usesProgram preceding age outside permittedInside complete clean, hv,
        inspection_exact usesProgram preceding age outside permittedInside complete clean⟩
  · intro elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime
    exact (maximum_call env store elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      maximum elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime,
      hv,
        maximum_exact elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Icing
