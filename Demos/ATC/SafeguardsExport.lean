module

public import Demos.ATC.SafeguardsVerified
public import Verified.Call
public import Demos.ATC.SafeguardsProof

@[expose] public section

namespace Demos.ATC.Safeguards

open Wasm LeanExe.Pipeline


def obstructionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (jurisdiction identified study authorized removed marked lighted : UInt64),
    let out := obstruction jurisdiction identified study authorized removed marked lighted
    Runs false env mod 2 store
      ([jurisdiction, identified, study, authorized, removed, marked,
      lighted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem obstruction_call : obstructionCall compiled.module := by
  intro env store jurisdiction identified study authorized removed marked lighted
  have h := compiled.obstruction.pure env store (jurisdiction, identified, study, authorized,
      removed, marked, lighted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def aidConstructionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (adverse authorized prevented : UInt64),
    let out := aidConstruction adverse authorized prevented
    Runs false env mod 3 store
      ([adverse, authorized, prevented].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem aidConstruction_call : aidConstructionCall compiled.module := by
  intro env store adverse authorized prevented
  have h := compiled.aidConstruction.pure env store (adverse, authorized, prevented)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def aidSecurityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (owned authorized protects assists : UInt64),
    let out := aidSecurity owned authorized protects assists
    Runs false env mod 4 store
      ([owned, authorized, protects, assists].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem aidSecurity_call : aidSecurityCall compiled.module := by
  intro env store owned authorized protects assists
  have h := compiled.aidSecurity.pure env store (owned, authorized, protects, assists)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def signalsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized visual electronic : UInt64),
    let out := signals authorized visual electronic
    Runs false env mod 5 store
      ([authorized, visual, electronic].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem signals_call : signalsCall compiled.module := by
  intro env store authorized visual electronic
  have h := compiled.signals.pure env store (authorized, visual, electronic)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def publicEntryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized people vehicles area compliantFence : UInt64),
    let out := publicEntry authorized people vehicles area compliantFence
    Runs false env mod 6 store
      ([authorized, people, vehicles, area, compliantFence].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem publicEntry_call : publicEntryCall compiled.module := by
  intro env store authorized people vehicles area compliantFence
  have h := compiled.publicEntry.pure env store (authorized, people, vehicles, area, compliantFence)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def blastCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized people property : UInt64),
    let out := blast authorized people property
    Runs false env mod 7 store
      ([authorized, people, property].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem blast_call : blastCall compiled.module := by
  intro env store authorized people property
  have h := compiled.blast.pure env store (authorized, people, property)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def workAreaCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (construction unusable movement carrier : UInt64),
    let out := workArea construction unusable movement carrier
    Runs false env mod 8 store
      ([construction, unusable, movement, carrier].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem workArea_call : workAreaCall compiled.module := by
  intro env store construction unusable movement carrier
  have h := compiled.workArea.pure env store (construction, unusable, movement, carrier)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def workAccessCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (equipment road affects : UInt64),
    let out := workAccess equipment road affects
    Runs false env mod 9 store
      ([equipment, road, affects].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem workAccess_call : workAccessCall compiled.module := by
  intro env store equipment road affects
  have h := compiled.workAccess.pure env store (equipment, road, affects)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def aidAreaCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (adjacent degraded failure : UInt64),
    let out := aidArea adjacent degraded failure
    Runs false env mod 10 store
      ([adjacent, degraded, failure].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem aidArea_call : aidAreaCall compiled.module := by
  intro env store adjacent degraded failure
  have h := compiled.aidArea.pure env store (adjacent, degraded, failure)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def markingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applies authorized marked : UInt64),
    let out := marking applies authorized marked
    Runs false env mod 11 store
      ([applies, authorized, marked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem marking_call : markingCall compiled.module := by
  intro env store applies authorized marked
  have h := compiled.marking.pure env store (applies, authorized, marked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lightingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applies appropriate authorized lighted : UInt64),
    let out := lighting applies appropriate authorized lighted
    Runs false env mod 12 store
      ([applies, appropriate, authorized, lighted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lighting_call : lightingCall compiled.module := by
  intro env store applies appropriate authorized lighted
  have h := compiled.lighting.pure env store (applies, appropriate, authorized, lighted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def utilitiesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized procedures : UInt64),
    let out := utilities authorized procedures
    Runs false env mod 13 store
      ([authorized, procedures].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem utilities_call : utilitiesCall compiled.module := by
  intro env store authorized procedures
  have h := compiled.utilities.pure env store (authorized, procedures)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def restrictionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (uncorrected affected authorized usePlanned : UInt64),
    let out := restriction uncorrected affected authorized usePlanned
    Runs false env mod 14 store
      ([uncorrected, affected, authorized, usePlanned].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem restriction_call : restrictionCall compiled.module := by
  intro env store uncorrected affected authorized usePlanned
  have h := compiled.restriction.pure env store (uncorrected, affected, authorized, usePlanned)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "obstruction", 2), (0, "aidConstruction", 3),
      (0, "aidSecurity", 4), (0, "signals", 5), (0, "publicEntry", 6), (0, "blast", 7),
      (0, "workArea", 8), (0, "workAccess", 9), (0, "aidArea", 10), (0, "marking", 11),
      (0, "lighting", 12), (0, "utilities", 13), (0, "restriction", 14),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "obstruction" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "aidConstruction" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "aidSecurity" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "signals" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "publicEntry" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "blast" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "workArea" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "workAccess" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "aidArea" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "marking" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lighting" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "utilities" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "restriction" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    obstructionCall mod ∧ aidConstructionCall mod ∧ aidSecurityCall mod ∧ signalsCall mod ∧
      publicEntryCall mod ∧ blastCall mod ∧ workAreaCall mod ∧ workAccessCall mod ∧
      aidAreaCall mod ∧ markingCall mod ∧ lightingCall mod ∧ utilitiesCall mod ∧
      restrictionCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, obstruction_call, aidConstruction_call, aidSecurity_call, signals_call,
      publicEntry_call, blast_call, workArea_call, workAccess_call, aidArea_call, marking_call,
      lighting_call, utilities_call, restriction_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (jurisdiction identified study authorized removed marked lighted : UInt64),
      Runs false env m 2 store
        ([jurisdiction, identified, study, authorized, removed, marked, lighted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (jurisdiction ≤ 1 ∧ identified ≤ 1 ∧ study ≤ 1 ∧ authorized ≤ 1 ∧ removed ≤ 1 ∧
              marked ≤ 1 ∧ lighted ≤ 1)
      (Obstruction (jurisdiction = 1) (identified = 1) (study = 1) (authorized = 1) (removed =
              1) (marked = 1) (lighted = 1)) r)) ∧
    (∀ (adverse authorized prevented : UInt64),
      Runs false env m 3 store
        ([adverse, authorized, prevented].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (adverse ≤ 1 ∧ authorized ≤ 1 ∧ prevented ≤ 1)
      (AidConstruction (adverse = 1) (authorized = 1) (prevented = 1)) r)) ∧
    (∀ (owned authorized protects assists : UInt64),
      Runs false env m 4 store
        ([owned, authorized, protects, assists].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (owned ≤ 1 ∧ authorized ≤ 1 ∧ protects ≤ 1 ∧ assists ≤ 1)
      (AidSecurity (owned = 1) (authorized = 1) (protects = 1) (assists = 1)) r)) ∧
    (∀ (authorized visual electronic : UInt64),
      Runs false env m 5 store
        ([authorized, visual, electronic].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ visual ≤ 1 ∧ electronic ≤ 1)
      (Signals (authorized = 1) (visual = 1) (electronic = 1)) r)) ∧
    (∀ (authorized people vehicles area compliantFence : UInt64),
      Runs false env m 6 store
        ([authorized, people, vehicles, area, compliantFence].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ people ≤ 1 ∧ vehicles ≤ 1 ∧ area ≤ 1 ∧ compliantFence ≤ 1)
      (PublicEntry (authorized = 1) (people = 1) (vehicles = 1) (area = 1) (compliantFence = 1))
              r)) ∧
    (∀ (authorized people property : UInt64),
      Runs false env m 7 store
        ([authorized, people, property].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ people ≤ 1 ∧ property ≤ 1)
      (Blast (authorized = 1) (people = 1) (property = 1)) r)) ∧
    (∀ (construction unusable movement carrier : UInt64),
      Runs false env m 8 store
        ([construction, unusable, movement, carrier].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (construction ≤ 1 ∧ unusable ≤ 1 ∧ movement ≤ 1 ∧ carrier ≤ 1)
      (WorkArea (construction = 1) (unusable = 1) (movement = 1) (carrier = 1)) r)) ∧
    (∀ (equipment road affects : UInt64),
      Runs false env m 9 store
        ([equipment, road, affects].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (equipment ≤ 1 ∧ road ≤ 1 ∧ affects ≤ 1)
      (WorkAccess (equipment = 1) (road = 1) (affects = 1)) r)) ∧
    (∀ (adjacent degraded failure : UInt64),
      Runs false env m 10 store
        ([adjacent, degraded, failure].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (adjacent ≤ 1 ∧ degraded ≤ 1 ∧ failure ≤ 1)
      (AidArea (adjacent = 1) (degraded = 1) (failure = 1)) r)) ∧
    (∀ (applies authorized marked : UInt64),
      Runs false env m 11 store
        ([applies, authorized, marked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applies ≤ 1 ∧ authorized ≤ 1 ∧ marked ≤ 1)
      (Marking (applies = 1) (authorized = 1) (marked = 1)) r)) ∧
    (∀ (applies appropriate authorized lighted : UInt64),
      Runs false env m 12 store
        ([applies, appropriate, authorized, lighted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applies ≤ 1 ∧ appropriate ≤ 1 ∧ authorized ≤ 1 ∧ lighted ≤ 1)
      (Lighting (applies = 1) (appropriate = 1) (authorized = 1) (lighted = 1)) r)) ∧
    (∀ (authorized procedures : UInt64),
      Runs false env m 13 store
        ([authorized, procedures].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ procedures ≤ 1)
      (Utilities (authorized = 1) (procedures = 1)) r)) ∧
    (∀ (uncorrected affected authorized usePlanned : UInt64),
      Runs false env m 14 store
        ([uncorrected, affected, authorized, usePlanned].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (uncorrected ≤ 1 ∧ affected ≤ 1 ∧ authorized ≤ 1 ∧ usePlanned ≤ 1)
      (Restriction (uncorrected = 1) (affected = 1) (authorized = 1) (usePlanned = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro jurisdiction identified study authorized removed marked lighted
    exact (obstruction_call env store jurisdiction identified study authorized removed marked lighted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      obstruction jurisdiction identified study authorized removed marked lighted, hv,
        obstruction_exact jurisdiction identified study authorized removed marked lighted⟩
  · intro adverse authorized prevented
    exact (aidConstruction_call env store adverse authorized prevented).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, aidConstruction adverse authorized prevented, hv,
        aidConstruction_exact adverse authorized prevented⟩
  · intro owned authorized protects assists
    exact (aidSecurity_call env store owned authorized protects assists).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, aidSecurity owned authorized protects assists, hv,
        aidSecurity_exact owned authorized protects assists⟩
  · intro authorized visual electronic
    exact (signals_call env store authorized visual electronic).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, signals authorized visual electronic, hv,
        signals_exact authorized visual electronic⟩
  · intro authorized people vehicles area compliantFence
    exact (publicEntry_call env store authorized people vehicles area compliantFence).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, publicEntry authorized people vehicles area compliantFence, hv,
        publicEntry_exact authorized people vehicles area compliantFence⟩
  · intro authorized people property
    exact (blast_call env store authorized people property).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, blast authorized people property, hv,
        blast_exact authorized people property⟩
  · intro construction unusable movement carrier
    exact (workArea_call env store construction unusable movement carrier).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, workArea construction unusable movement carrier, hv,
        workArea_exact construction unusable movement carrier⟩
  · intro equipment road affects
    exact (workAccess_call env store equipment road affects).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, workAccess equipment road affects, hv,
        workAccess_exact equipment road affects⟩
  · intro adjacent degraded failure
    exact (aidArea_call env store adjacent degraded failure).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, aidArea adjacent degraded failure, hv,
        aidArea_exact adjacent degraded failure⟩
  · intro applies authorized marked
    exact (marking_call env store applies authorized marked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, marking applies authorized marked, hv,
        marking_exact applies authorized marked⟩
  · intro applies appropriate authorized lighted
    exact (lighting_call env store applies appropriate authorized lighted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lighting applies appropriate authorized lighted, hv,
        lighting_exact applies appropriate authorized lighted⟩
  · intro authorized procedures
    exact (utilities_call env store authorized procedures).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, utilities authorized procedures, hv,
        utilities_exact authorized procedures⟩
  · intro uncorrected affected authorized usePlanned
    exact (restriction_call env store uncorrected affected authorized usePlanned).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, restriction uncorrected affected authorized usePlanned, hv,
        restriction_exact uncorrected affected authorized usePlanned⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Safeguards
