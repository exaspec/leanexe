module

public import Demos.ATC.DisplayVerified
public import Verified.Call
public import Demos.ATC.DisplayProof

@[expose] public section

namespace Demos.ATC.Display

open Wasm LeanExe.Pipeline


def overlapCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (conflict mode ceiling visibility : UInt64),
    let out := overlap conflict mode ceiling visibility
    Runs false env mod 2 store
      ([conflict, mode, ceiling, visibility].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem overlap_call : overlapCall compiled.module := by
  intro env store conflict mode ceiling visibility
  have h := compiled.overlap.pure env store (conflict, mode, ceiling, visibility)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def indicatorCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (outage cooperative enabled : UInt64),
    let out := indicator outage cooperative enabled
    Runs false env mod 3 store
      ([outage, cooperative, enabled].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem indicator_call : indicatorCall compiled.module := by
  intro env store outage cooperative enabled
  have h := compiled.indicator.pure env store (outage, cooperative, enabled)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def purposeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (certified use reviewed authorized : UInt64),
    let out := purpose certified use reviewed authorized
    Runs false env mod 4 store
      ([certified, use, reviewed, authorized].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem purpose_call : purposeCall compiled.module := by
  intro env store certified use reviewed authorized
  have h := compiled.purpose.pure env store (certified, use, reviewed, authorized)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def briefCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (during promptly : UInt64),
    let out := brief during promptly
    Runs false env mod 5 store
      ([during, promptly].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem brief_call : briefCall compiled.module := by
  intro env store during promptly
  have h := compiled.brief.pure env store (during, promptly)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def augmentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (used : UInt64),
    let out := augment used
    Runs false env mod 6 store
      ([used].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem augment_call : augmentCall compiled.module := by
  intro env store used
  have h := compiled.augment.pure env store (used)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def continuousCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (running : UInt64),
    let out := continuous running
    Runs false env mod 7 store
      ([running].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem continuous_call : continuousCall compiled.module := by
  intro env store running
  have h := compiled.continuous.pure env store (running)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def identifyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (reported visual identified : UInt64),
    let out := identify reported visual identified
    Runs false env mod 8 store
      ([reported, visual, identified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem identify_call : identifyCall compiled.module := by
  intro env store reported visual identified
  have h := compiled.identify.pure env store (reported, visual, identified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def spuriousCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (visible tower vehicle pilot : UInt64),
    let out := spurious visible tower vehicle pilot
    Runs false env mod 9 store
      ([visible, tower, vehicle, pilot].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem spurious_call : spuriousCall compiled.module := by
  intro env store visible tower vehicle pilot
  have h := compiled.spurious.pure env store (visible, tower, vehicle, pilot)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def suppressCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (reported visual verified : UInt64),
    let out := suppress reported visual verified
    Runs false env mod 10 store
      ([reported, visual, verified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem suppress_call : suppressCall compiled.module := by
  intro env store reported visual verified
  have h := compiled.suppress.pure env store (reported, visual, verified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def recordedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (dropped entry : UInt64),
    let out := recorded dropped entry
    Runs false env mod 11 store
      ([dropped, entry].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem recorded_call : recordedCall compiled.module := by
  intro env store dropped entry
  have h := compiled.recorded.pure env store (dropped, entry)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def headingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (exact emergency agreed : UInt64),
    let out := heading exact emergency agreed
    Runs false env mod 12 store
      ([exact, emergency, agreed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem heading_call : headingCall compiled.module := by
  intro env store exact emergency agreed
  have h := compiled.heading.pure env store (exact, emergency, agreed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def unidentifiedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (unknownTarget : UInt64),
    let out := unidentified unknownTarget
    Runs false env mod 13 store
      ([unknownTarget].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem unidentified_call : unidentifiedCall compiled.module := by
  intro env store unknownTarget
  have h := compiled.unidentified.pure env store (unknownTarget)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def assessCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (immediate visual display : UInt64),
    let out := assess immediate visual display
    Runs false env mod 14 store
      ([immediate, visual, display].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem assess_call : assessCall compiled.module := by
  intro env store immediate visual display
  have h := compiled.assess.pure env store (immediate, visual, display)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def airborneCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (formation crossing acceptable goAround diversion : UInt64),
    let out := airborne formation crossing acceptable goAround diversion
    Runs false env mod 15 store
      ([formation, crossing, acceptable, goAround, diversion].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem airborne_call : airborneCall compiled.module := by
  intro env store formation crossing acceptable goAround diversion
  have h := compiled.airborne.pure env store (formation, crossing, acceptable, goAround, diversion)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def taxiwayCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (goAround : UInt64),
    let out := taxiway goAround
    Runs false env mod 16 store
      ([goAround].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxiway_call : taxiwayCall compiled.module := by
  intro env store goAround
  have h := compiled.taxiway.pure env store (goAround)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pairedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (goAround separated : UInt64),
    let out := paired goAround separated
    Runs false env mod 17 store
      ([goAround, separated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem paired_call : pairedCall compiled.module := by
  intro env store goAround separated
  have h := compiled.paired.pure env store (goAround, separated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def responseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (issued judged : UInt64),
    let out := response issued judged
    Runs false env mod 18 store
      ([issued, judged].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem response_call : responseCall compiled.module := by
  intro env store issued judged
  have h := compiled.response.pure env store (issued, judged)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "overlap", 2), (0, "indicator", 3), (0, "purpose", 4),
      (0, "brief", 5), (0, "augment", 6), (0, "continuous", 7), (0, "identify", 8),
      (0, "spurious", 9), (0, "suppress", 10), (0, "recorded", 11), (0, "heading", 12),
      (0, "unidentified", 13), (0, "assess", 14), (0, "airborne", 15), (0, "taxiway", 16),
      (0, "paired", 17), (0, "response", 18),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "overlap" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "indicator" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "purpose" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "brief" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "augment" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "continuous" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "identify" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "spurious" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "suppress" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "recorded" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "heading" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "unidentified" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "assess" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "airborne" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "taxiway" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "paired" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "response" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    overlapCall mod ∧ indicatorCall mod ∧ purposeCall mod ∧ briefCall mod ∧ augmentCall mod ∧
      continuousCall mod ∧ identifyCall mod ∧ spuriousCall mod ∧ suppressCall mod ∧
      recordedCall mod ∧ headingCall mod ∧ unidentifiedCall mod ∧ assessCall mod ∧
      airborneCall mod ∧ taxiwayCall mod ∧ pairedCall mod ∧ responseCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, overlap_call, indicator_call, purpose_call, brief_call, augment_call,
      continuous_call, identify_call, spurious_call, suppress_call, recorded_call, heading_call,
      unidentified_call, assess_call, airborne_call, taxiway_call, paired_call, response_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (conflict mode ceiling visibility : UInt64),
      Runs false env m 2 store
        ([conflict, mode, ceiling, visibility].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (conflict ≤ 1 ∧ mode ≤ 2)
      (Overlap (conflict = 1) mode.toNat ceiling.toNat visibility.toNat) r)) ∧
    (∀ (outage cooperative enabled : UInt64),
      Runs false env m 3 store
        ([outage, cooperative, enabled].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (outage ≤ 1 ∧ cooperative ≤ 1 ∧ enabled ≤ 1)
      (Indicator (outage = 1) (cooperative = 1) (enabled = 1)) r)) ∧
    (∀ (certified use reviewed authorized : UInt64),
      Runs false env m 4 store
        ([certified, use, reviewed, authorized].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (certified ≤ 1 ∧ use ≤ 5 ∧ reviewed ≤ 1 ∧ authorized ≤ 1)
      (Purpose (certified = 1) use.toNat (reviewed = 1) (authorized = 1)) r)) ∧
    (∀ (during promptly : UInt64),
      Runs false env m 5 store
        ([during, promptly].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (during ≤ 1 ∧ promptly ≤ 1)
      (Brief (during = 1) (promptly = 1)) r)) ∧
    (∀ (used : UInt64),
      Runs false env m 6 store
        ([used].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (used ≤ 1)
      (Augment (used = 1)) r)) ∧
    (∀ (running : UInt64),
      Runs false env m 7 store
        ([running].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (running ≤ 1)
      (Continuous (running = 1)) r)) ∧
    (∀ (reported visual identified : UInt64),
      Runs false env m 8 store
        ([reported, visual, identified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (reported ≤ 1 ∧ visual ≤ 1 ∧ identified ≤ 1)
      (Identify (reported = 1) (visual = 1) (identified = 1)) r)) ∧
    (∀ (visible tower vehicle pilot : UInt64),
      Runs false env m 9 store
        ([visible, tower, vehicle, pilot].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (visible ≤ 1 ∧ tower ≤ 1 ∧ vehicle ≤ 1 ∧ pilot ≤ 1)
      (Spurious (visible = 1) (tower = 1) (vehicle = 1) (pilot = 1)) r)) ∧
    (∀ (reported visual verified : UInt64),
      Runs false env m 10 store
        ([reported, visual, verified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (reported ≤ 1 ∧ visual ≤ 1 ∧ verified ≤ 1)
      (Suppress (reported = 1) (visual = 1) (verified = 1)) r)) ∧
    (∀ (dropped entry : UInt64),
      Runs false env m 11 store
        ([dropped, entry].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (dropped ≤ 1 ∧ entry ≤ 1)
      (Recorded (dropped = 1) (entry = 1)) r)) ∧
    (∀ (exact emergency agreed : UInt64),
      Runs false env m 12 store
        ([exact, emergency, agreed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (exact ≤ 1 ∧ emergency ≤ 1 ∧ agreed ≤ 1)
      (Heading (exact = 1) (emergency = 1) (agreed = 1)) r)) ∧
    (∀ (unknownTarget : UInt64),
      Runs false env m 13 store
        ([unknownTarget].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (unknownTarget ≤ 1)
      (Unidentified (unknownTarget = 1)) r)) ∧
    (∀ (immediate visual display : UInt64),
      Runs false env m 14 store
        ([immediate, visual, display].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (immediate ≤ 1 ∧ visual ≤ 1 ∧ display ≤ 1)
      (Assess (immediate = 1) (visual = 1) (display = 1)) r)) ∧
    (∀ (formation crossing acceptable goAround diversion : UInt64),
      Runs false env m 15 store
        ([formation, crossing, acceptable, goAround, diversion].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (formation ≤ 1 ∧ crossing ≤ 1 ∧ acceptable ≤ 1 ∧ goAround ≤ 1 ∧ diversion ≤ 1)
      (Airborne (formation = 1) (crossing = 1) (acceptable = 1) (goAround = 1) (diversion = 1))
              r)) ∧
    (∀ (goAround : UInt64),
      Runs false env m 16 store
        ([goAround].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (goAround ≤ 1)
      (Taxiway (goAround = 1)) r)) ∧
    (∀ (goAround separated : UInt64),
      Runs false env m 17 store
        ([goAround, separated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (goAround ≤ 1 ∧ separated ≤ 1)
      (Paired (goAround = 1) (separated = 1)) r)) ∧
    (∀ (issued judged : UInt64),
      Runs false env m 18 store
        ([issued, judged].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (issued ≤ 1 ∧ judged ≤ 1)
      (Response (issued = 1) (judged = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro conflict mode ceiling visibility
    exact (overlap_call env store conflict mode ceiling visibility).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, overlap conflict mode ceiling visibility, hv,
        overlap_exact conflict mode ceiling visibility⟩
  · intro outage cooperative enabled
    exact (indicator_call env store outage cooperative enabled).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, indicator outage cooperative enabled, hv,
        indicator_exact outage cooperative enabled⟩
  · intro certified use reviewed authorized
    exact (purpose_call env store certified use reviewed authorized).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, purpose certified use reviewed authorized, hv,
        purpose_exact certified use reviewed authorized⟩
  · intro during promptly
    exact (brief_call env store during promptly).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, brief during promptly, hv,
        brief_exact during promptly⟩
  · intro used
    exact (augment_call env store used).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, augment used, hv,
        augment_exact used⟩
  · intro running
    exact (continuous_call env store running).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, continuous running, hv,
        continuous_exact running⟩
  · intro reported visual identified
    exact (identify_call env store reported visual identified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, identify reported visual identified, hv,
        identify_exact reported visual identified⟩
  · intro visible tower vehicle pilot
    exact (spurious_call env store visible tower vehicle pilot).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, spurious visible tower vehicle pilot, hv,
        spurious_exact visible tower vehicle pilot⟩
  · intro reported visual verified
    exact (suppress_call env store reported visual verified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, suppress reported visual verified, hv,
        suppress_exact reported visual verified⟩
  · intro dropped entry
    exact (recorded_call env store dropped entry).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, recorded dropped entry, hv,
        recorded_exact dropped entry⟩
  · intro exact emergency agreed
    exact (heading_call env store exact emergency agreed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, heading exact emergency agreed, hv,
        heading_exact exact emergency agreed⟩
  · intro unknownTarget
    exact (unidentified_call env store unknownTarget).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, unidentified unknownTarget, hv,
        unidentified_exact unknownTarget⟩
  · intro immediate visual display
    exact (assess_call env store immediate visual display).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, assess immediate visual display, hv,
        assess_exact immediate visual display⟩
  · intro formation crossing acceptable goAround diversion
    exact (airborne_call env store formation crossing acceptable goAround diversion).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, airborne formation crossing acceptable goAround diversion, hv,
        airborne_exact formation crossing acceptable goAround diversion⟩
  · intro goAround
    exact (taxiway_call env store goAround).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, taxiway goAround, hv,
        taxiway_exact goAround⟩
  · intro goAround separated
    exact (paired_call env store goAround separated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, paired goAround separated, hv,
        paired_exact goAround separated⟩
  · intro issued judged
    exact (response_call env store issued judged).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, response issued judged, hv,
        response_exact issued judged⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Display
