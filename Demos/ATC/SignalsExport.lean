module

public import Demos.ATC.SignalsVerified
public import Verified.Call
public import Demos.ATC.SignalsProof

@[expose] public section

namespace Demos.ATC.Signals

open Wasm LeanExe.Pipeline


def meaningOfCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (audience signal meaning : UInt64),
    let out := meaningOf audience signal meaning
    Runs false env mod 2 store
      ([audience, signal, meaning].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem meaningOf_call : meaningOfCall compiled.module := by
  intro env store audience signal meaning
  have h := compiled.meaningOf.pure env store (audience, signal, meaning)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def communicationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (noRadio byLight : UInt64),
    let out := communication noRadio byLight
    Runs false env mod 3 store
      ([noRadio, byLight].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem communication_call : communicationCall compiled.module := by
  intro env store noRadio byLight
  have h := compiled.communication.pure env store (noRadio, byLight)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def warningCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (converging collision mechanical unaware other warned : UInt64),
    let out := warning converging collision mechanical unaware other warned
    Runs false env mod 4 store
      ([converging, collision, mechanical, unaware, other, warned].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem warning_call : warningCall compiled.module := by
  intro env store converging collision mechanical unaware other warned
  have h := compiled.warning.pure env store (converging, collision, mechanical, unaware, other, warned)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def acknowledgeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (kind night gesture : UInt64),
    let out := acknowledge kind night gesture
    Runs false env mod 5 store
      ([kind, night, gesture].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem acknowledge_call : acknowledgeCall compiled.module := by
  intro env store kind night gesture
  have h := compiled.acknowledge.pure env store (kind, night, gesture)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def positionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (visual impossible operatorReport asde : UInt64),
    let out := position visual impossible operatorReport asde
    Runs false env mod 6 store
      ([visual, impossible, operatorReport, asde].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem position_call : positionCall compiled.module := by
  intro env store visual impossible operatorReport asde
  have h := compiled.position.pure env store (visual, impossible, operatorReport, asde)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def scanCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (isLocal maxScan assisted : UInt64),
    let out := scan isLocal maxScan assisted
    Runs false env mod 7 store
      ([isLocal, maxScan, assisted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem scan_call : scanCall compiled.module := by
  intro env store isLocal maxScan assisted
  have h := compiled.scan.pure env store (isLocal, maxScan, assisted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def designationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (supervisor inCharge : UInt64),
    let out := designation supervisor inCharge
    Runs false env mod 8 store
      ([supervisor, inCharge].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem designation_call : designationCall compiled.module := by
  intro env store supervisor inCharge
  have h := compiled.designation.pure env store (supervisor, inCharge)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alignmentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (speed aligned calmRunway advantage program : UInt64),
    let out := alignment speed aligned calmRunway advantage program
    Runs false env mod 9 store
      ([speed, aligned, calmRunway, advantage, program].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem alignment_call : alignmentCall compiled.module := by
  intro env store speed aligned calmRunway advantage program
  have h := compiled.alignment.pure env store (speed, aligned, calmRunway, advantage, program)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def priorityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (windYieldsToDelay windYieldsToCapacity windYieldsToNoise : UInt64),
    let out := priority windYieldsToDelay windYieldsToCapacity windYieldsToNoise
    Runs false env mod 10 store
      ([windYieldsToDelay, windYieldsToCapacity, windYieldsToNoise].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem priority_call : priorityCall compiled.module := by
  intro env store windYieldsToDelay windYieldsToCapacity windYieldsToNoise
  have h := compiled.priority.pure env store (windYieldsToDelay, windYieldsToCapacity, windYieldsToNoise)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def preferenceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (honored practicable sensitive advised : UInt64),
    let out := preference honored practicable sensitive advised
    Runs false env mod 11 store
      ([honored, practicable, sensitive, advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem preference_call : preferenceCall compiled.module := by
  intro env store honored practicable sensitive advised
  have h := compiled.preference.pure env store (honored, practicable, sensitive, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def stolCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested agreement : UInt64),
    let out := stol requested agreement
    Runs false env mod 12 store
      ([requested, agreement].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem stol_call : stolCall compiled.module := by
  intro env store requested agreement
  have h := compiled.stol.pure env store (requested, agreement)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lengthReportCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested issued : UInt64),
    let out := lengthReport requested issued
    Runs false env mod 13 store
      ([requested, issued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lengthReport_call : lengthReportCall compiled.module := by
  intro env store requested issued
  have h := compiled.lengthReport.pure env store (requested, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def tailwindCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (direction velocity calm : UInt64),
    let out := tailwind direction velocity calm
    Runs false env mod 14 store
      ([direction, velocity, calm].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem tailwind_call : tailwindCall compiled.module := by
  intro env store direction velocity calm
  have h := compiled.tailwind.pure env store (direction, velocity, calm)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "meaningOf", 2), (0, "communication", 3),
      (0, "warning", 4), (0, "acknowledge", 5), (0, "position", 6), (0, "scan", 7),
      (0, "designation", 8), (0, "alignment", 9), (0, "priority", 10), (0, "preference", 11),
      (0, "stol", 12), (0, "lengthReport", 13), (0, "tailwind", 14),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "meaningOf" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "communication" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "warning" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "acknowledge" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "position" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "scan" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "designation" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "alignment" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "priority" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "preference" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "stol" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lengthReport" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "tailwind" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    meaningOfCall mod ∧ communicationCall mod ∧ warningCall mod ∧ acknowledgeCall mod ∧
      positionCall mod ∧ scanCall mod ∧ designationCall mod ∧ alignmentCall mod ∧
      priorityCall mod ∧ preferenceCall mod ∧ stolCall mod ∧ lengthReportCall mod ∧
      tailwindCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, meaningOf_call, communication_call, warning_call, acknowledge_call,
      position_call, scan_call, designation_call, alignment_call, priority_call,
      preference_call, stol_call, lengthReport_call, tailwind_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (audience signal meaning : UInt64),
      Runs false env m 2 store
        ([audience, signal, meaning].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ audience ∧ audience ≤ 3 ∧ 1 ≤ signal ∧ signal ≤ 6 ∧ 1 ≤ meaning ∧ meaning
              ≤ 12)
      (MeaningOf audience.toNat signal.toNat meaning.toNat) r)) ∧
    (∀ (noRadio byLight : UInt64),
      Runs false env m 3 store
        ([noRadio, byLight].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (noRadio ≤ 1 ∧ byLight ≤ 1)
      (Communication (noRadio = 1) (byLight = 1)) r)) ∧
    (∀ (converging collision mechanical unaware other warned : UInt64),
      Runs false env m 4 store
        ([converging, collision, mechanical, unaware, other, warned].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (converging ≤ 1 ∧ collision ≤ 1 ∧ mechanical ≤ 1 ∧ unaware ≤ 1 ∧ other ≤ 1 ∧
              warned ≤ 1)
      (Warning (converging = 1) (collision = 1) (mechanical = 1) (unaware = 1) (other = 1)
              (warned = 1)) r)) ∧
    (∀ (kind night gesture : UInt64),
      Runs false env m 5 store
        ([kind, night, gesture].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ kind ∧ kind ≤ 4 ∧ night ≤ 1 ∧ 1 ≤ gesture ∧ gesture ≤ 8)
      (Acknowledge kind.toNat (night = 1) gesture.toNat) r)) ∧
    (∀ (visual impossible operatorReport asde : UInt64),
      Runs false env m 6 store
        ([visual, impossible, operatorReport, asde].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (visual ≤ 1 ∧ impossible ≤ 1 ∧ operatorReport ≤ 1 ∧ asde ≤ 1)
      (Position (visual = 1) (impossible = 1) (operatorReport = 1) (asde = 1)) r)) ∧
    (∀ (isLocal maxScan assisted : UInt64),
      Runs false env m 7 store
        ([isLocal, maxScan, assisted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (isLocal ≤ 1 ∧ maxScan ≤ 1 ∧ assisted ≤ 1)
      (Scan (isLocal = 1) (maxScan = 1) (assisted = 1)) r)) ∧
    (∀ (supervisor inCharge : UInt64),
      Runs false env m 8 store
        ([supervisor, inCharge].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (supervisor ≤ 1 ∧ inCharge ≤ 1)
      (Designation (supervisor = 1) (inCharge = 1)) r)) ∧
    (∀ (speed aligned calmRunway advantage program : UInt64),
      Runs false env m 9 store
        ([speed, aligned, calmRunway, advantage, program].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (aligned ≤ 1 ∧ calmRunway ≤ 1 ∧ advantage ≤ 1 ∧ program ≤ 1)
      (Alignment speed.toNat (aligned = 1) (calmRunway = 1) (advantage = 1) (program = 1)) r)) ∧
    (∀ (windYieldsToDelay windYieldsToCapacity windYieldsToNoise : UInt64),
      Runs false env m 10 store
        ([windYieldsToDelay, windYieldsToCapacity, windYieldsToNoise].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (windYieldsToDelay ≤ 1 ∧ windYieldsToCapacity ≤ 1 ∧ windYieldsToNoise ≤ 1)
      (Priority (windYieldsToDelay = 1) (windYieldsToCapacity = 1) (windYieldsToNoise = 1)) r)) ∧
    (∀ (honored practicable sensitive advised : UInt64),
      Runs false env m 11 store
        ([honored, practicable, sensitive, advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (honored ≤ 1 ∧ practicable ≤ 1 ∧ sensitive ≤ 1 ∧ advised ≤ 1)
      (Preference (honored = 1) (practicable = 1) (sensitive = 1) (advised = 1)) r)) ∧
    (∀ (requested agreement : UInt64),
      Runs false env m 12 store
        ([requested, agreement].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ agreement ≤ 1)
      (Stol (requested = 1) (agreement = 1)) r)) ∧
    (∀ (requested issued : UInt64),
      Runs false env m 13 store
        ([requested, issued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ issued ≤ 1)
      (LengthReport (requested = 1) (issued = 1)) r)) ∧
    (∀ (direction velocity calm : UInt64),
      Runs false env m 14 store
        ([direction, velocity, calm].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (direction ≤ 1 ∧ velocity ≤ 1 ∧ calm ≤ 1)
      (Tailwind (direction = 1) (velocity = 1) (calm = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro audience signal meaning
    exact (meaningOf_call env store audience signal meaning).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, meaningOf audience signal meaning, hv,
        meaningOf_exact audience signal meaning⟩
  · intro noRadio byLight
    exact (communication_call env store noRadio byLight).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, communication noRadio byLight, hv,
        communication_exact noRadio byLight⟩
  · intro converging collision mechanical unaware other warned
    exact (warning_call env store converging collision mechanical unaware other warned).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, warning converging collision mechanical unaware other warned, hv,
        warning_exact converging collision mechanical unaware other warned⟩
  · intro kind night gesture
    exact (acknowledge_call env store kind night gesture).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, acknowledge kind night gesture, hv,
        acknowledge_exact kind night gesture⟩
  · intro visual impossible operatorReport asde
    exact (position_call env store visual impossible operatorReport asde).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, position visual impossible operatorReport asde, hv,
        position_exact visual impossible operatorReport asde⟩
  · intro isLocal maxScan assisted
    exact (scan_call env store isLocal maxScan assisted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, scan isLocal maxScan assisted, hv,
        scan_exact isLocal maxScan assisted⟩
  · intro supervisor inCharge
    exact (designation_call env store supervisor inCharge).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, designation supervisor inCharge, hv,
        designation_exact supervisor inCharge⟩
  · intro speed aligned calmRunway advantage program
    exact (alignment_call env store speed aligned calmRunway advantage program).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, alignment speed aligned calmRunway advantage program, hv,
        alignment_exact speed aligned calmRunway advantage program⟩
  · intro windYieldsToDelay windYieldsToCapacity windYieldsToNoise
    exact (priority_call env store windYieldsToDelay windYieldsToCapacity windYieldsToNoise).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, priority windYieldsToDelay windYieldsToCapacity windYieldsToNoise, hv,
        priority_exact windYieldsToDelay windYieldsToCapacity windYieldsToNoise⟩
  · intro honored practicable sensitive advised
    exact (preference_call env store honored practicable sensitive advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, preference honored practicable sensitive advised, hv,
        preference_exact honored practicable sensitive advised⟩
  · intro requested agreement
    exact (stol_call env store requested agreement).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, stol requested agreement, hv,
        stol_exact requested agreement⟩
  · intro requested issued
    exact (lengthReport_call env store requested issued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lengthReport requested issued, hv,
        lengthReport_exact requested issued⟩
  · intro direction velocity calm
    exact (tailwind_call env store direction velocity calm).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, tailwind direction velocity calm, hv,
        tailwind_exact direction velocity calm⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Signals
