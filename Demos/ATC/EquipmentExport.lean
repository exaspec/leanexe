module

public import Demos.ATC.EquipmentVerified
public import Verified.Call
public import Demos.ATC.EquipmentProof

@[expose] public section

namespace Demos.ATC.Equipment

open Wasm LeanExe.Pipeline


def raisedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (normal requested jetLanding failure indication exempt mayRemain up : UInt64),
    let out := raised normal requested jetLanding failure indication exempt mayRemain up
    Runs false env mod 2 store
      ([normal, requested, jetLanding, failure, indication, exempt, mayRemain,
      up].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem raised_call : raisedCall compiled.module := by
  intro env store normal requested jetLanding failure indication exempt mayRemain up
  have h := compiled.raised.pure env store (normal, requested, jetLanding, failure, indication,
      exempt, mayRemain, up)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def endChoiceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approachRequested approachSelected : UInt64),
    let out := endChoice approachRequested approachSelected
    Runs false env mod 3 store
      ([approachRequested, approachSelected].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem endChoice_call : endChoiceCall compiled.module := by
  intro env store approachRequested approachSelected
  have h := compiled.endChoice.pure env store (approachRequested, approachSelected)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def remainCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (usaf senior departure transient military freezing malfunction advised : UInt64),
    let out := remain usaf senior departure transient military freezing malfunction advised
    Runs false env mod 4 store
      ([usaf, senior, departure, transient, military, freezing, malfunction,
      advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem remain_call : remainCall compiled.module := by
  intro env store usaf senior departure transient military freezing malfunction advised
  have h := compiled.remain.pure env store (usaf, senior, departure, transient, military,
      freezing, malfunction, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def cableCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (civil army published informed distance : UInt64),
    let out := cable civil army published informed distance
    Runs false env mod 5 store
      ([civil, army, published, informed, distance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem cable_call : cableCall compiled.module := by
  intro env store civil army published informed distance
  have h := compiled.cable.pure env store (civil, army, published, informed, distance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def indicationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested pilotTold : UInt64),
    let out := indication requested pilotTold
    Runs false env mod 6 store
      ([requested, pilotTold].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem indication_call : indicationCall compiled.module := by
  intro env store requested pilotTold
  have h := compiled.indication.pure env store (requested, pilotTold)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def availabilityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested timePermits advised : UInt64),
    let out := availability requested timePermits advised
    Runs false env mod 7 store
      ([requested, timePermits, advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem availability_call : availabilityCall compiled.module := by
  intro env store requested timePermits advised
  have h := compiled.availability.pure env store (requested, timePermits, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alarmCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (practice emergency notifications localProcedure immediate : UInt64),
    let out := alarm practice emergency notifications localProcedure immediate
    Runs false env mod 8 store
      ([practice, emergency, notifications, localProcedure, immediate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem alarm_call : alarmCall compiled.module := by
  intro env store practice emergency notifications localProcedure immediate
  have h := compiled.alarm.pure env store (practice, emergency, notifications, localProcedure, immediate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def monitorCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (below operational : UInt64),
    let out := monitor below operational
    Runs false env mod 9 store
      ([below, operational].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem monitor_call : monitorCall compiled.module := by
  intro env store below operational
  have h := compiled.monitor.pure env store (below, operational)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def visibleCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (whenAlarm middle checked : UInt64),
    let out := visible whenAlarm middle checked
    Runs false env mod 10 store
      ([whenAlarm, middle, checked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem visible_call : visibleCall compiled.module := by
  intro env store whenAlarm middle checked
  have h := compiled.visible.pure env store (whenAlarm, middle, checked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def unreliableCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (whenAlarm middle inner resolved clearedAt advised immediate : UInt64),
    let out := unreliable whenAlarm middle inner resolved clearedAt advised immediate
    Runs false env mod 11 store
      ([whenAlarm, middle, inner, resolved, clearedAt, advised,
      immediate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem unreliable_call : unreliableCall compiled.module := by
  intro env store whenAlarm middle inner resolved clearedAt advised immediate
  have h := compiled.unreliable.pure env store (whenAlarm, middle, inner, resolved, clearedAt,
      advised, immediate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "raised", 2), (0, "endChoice", 3), (0, "remain", 4),
      (0, "cable", 5), (0, "indication", 6), (0, "availability", 7), (0, "alarm", 8),
      (0, "monitor", 9), (0, "visible", 10), (0, "unreliable", 11),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "raised" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "endChoice" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "remain" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "cable" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "indication" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "availability" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "alarm" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "monitor" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "visible" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "unreliable" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    raisedCall mod ∧ endChoiceCall mod ∧ remainCall mod ∧ cableCall mod ∧ indicationCall mod ∧
      availabilityCall mod ∧ alarmCall mod ∧ monitorCall mod ∧ visibleCall mod ∧
      unreliableCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, raised_call, endChoice_call, remain_call, cable_call, indication_call,
      availability_call, alarm_call, monitor_call, visible_call, unreliable_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (normal requested jetLanding failure indication exempt mayRemain up : UInt64),
      Runs false env m 2 store
        ([normal, requested, jetLanding, failure, indication, exempt, mayRemain, up].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (normal ≤ 1 ∧ requested ≤ 1 ∧ jetLanding ≤ 1 ∧ failure ≤ 1 ∧ indication ≤ 1 ∧
              exempt ≤ 1 ∧ mayRemain ≤ 1 ∧ up ≤ 1)
      (Raised (normal = 1) (requested = 1) (jetLanding = 1) (failure = 1) (indication = 1)
              (exempt = 1) (mayRemain = 1) (up = 1)) r)) ∧
    (∀ (approachRequested approachSelected : UInt64),
      Runs false env m 3 store
        ([approachRequested, approachSelected].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approachRequested ≤ 1 ∧ approachSelected ≤ 1)
      (EndChoice (approachRequested = 1) (approachSelected = 1)) r)) ∧
    (∀ (usaf senior departure transient military freezing malfunction advised : UInt64),
      Runs false env m 4 store
        ([usaf, senior, departure, transient, military, freezing, malfunction,
      advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (usaf ≤ 1 ∧ senior ≤ 1 ∧ departure ≤ 1 ∧ transient ≤ 1 ∧ military ≤ 1 ∧
              freezing ≤ 1 ∧ malfunction ≤ 1 ∧ advised ≤ 1)
      (Remain (usaf = 1) (senior = 1) (departure = 1) (transient = 1) (military = 1) (freezing =
              1) (malfunction = 1) (advised = 1)) r)) ∧
    (∀ (civil army published informed distance : UInt64),
      Runs false env m 5 store
        ([civil, army, published, informed, distance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (civil ≤ 1 ∧ army ≤ 1 ∧ published ≤ 1 ∧ informed ≤ 1 ∧ distance ≤ 1)
      (Cable (civil = 1) (army = 1) (published = 1) (informed = 1) (distance = 1)) r)) ∧
    (∀ (requested pilotTold : UInt64),
      Runs false env m 6 store
        ([requested, pilotTold].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ pilotTold ≤ 1)
      (Indication (requested = 1) (pilotTold = 1)) r)) ∧
    (∀ (requested timePermits advised : UInt64),
      Runs false env m 7 store
        ([requested, timePermits, advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ timePermits ≤ 1 ∧ advised ≤ 1)
      (Availability (requested = 1) (timePermits = 1) (advised = 1)) r)) ∧
    (∀ (practice emergency notifications localProcedure immediate : UInt64),
      Runs false env m 8 store
        ([practice, emergency, notifications, localProcedure, immediate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (practice ≤ 1 ∧ emergency ≤ 1 ∧ notifications ≤ 1 ∧ localProcedure ≤ 1 ∧
              immediate ≤ 1)
      (Alarm (practice = 1) (emergency = 1) (notifications = 1) (localProcedure = 1) (immediate
              = 1)) r)) ∧
    (∀ (below operational : UInt64),
      Runs false env m 9 store
        ([below, operational].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (below ≤ 1 ∧ operational ≤ 1)
      (Monitor (below = 1) (operational = 1)) r)) ∧
    (∀ (whenAlarm middle checked : UInt64),
      Runs false env m 10 store
        ([whenAlarm, middle, checked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (checked ≤ 1)
      (Visible whenAlarm.toNat middle.toNat (checked = 1)) r)) ∧
    (∀ (whenAlarm middle inner resolved clearedAt advised immediate : UInt64),
      Runs false env m 11 store
        ([whenAlarm, middle, inner, resolved, clearedAt, advised, immediate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (resolved ≤ 1 ∧ advised ≤ 1 ∧ immediate ≤ 1)
      (Unreliable whenAlarm.toNat middle.toNat inner.toNat (resolved = 1) clearedAt.toNat
              (advised = 1) (immediate = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro normal requested jetLanding failure indication exempt mayRemain up
    exact (raised_call env store normal requested jetLanding failure indication exempt mayRemain up).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, raised normal requested jetLanding failure indication exempt mayRemain up, hv,
        raised_exact normal requested jetLanding failure indication exempt mayRemain up⟩
  · intro approachRequested approachSelected
    exact (endChoice_call env store approachRequested approachSelected).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, endChoice approachRequested approachSelected, hv,
        endChoice_exact approachRequested approachSelected⟩
  · intro usaf senior departure transient military freezing malfunction advised
    exact (remain_call env store usaf senior departure transient military freezing malfunction advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      remain usaf senior departure transient military freezing malfunction advised, hv,
        remain_exact usaf senior departure transient military freezing malfunction advised⟩
  · intro civil army published informed distance
    exact (cable_call env store civil army published informed distance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, cable civil army published informed distance, hv,
        cable_exact civil army published informed distance⟩
  · intro requested pilotTold
    exact (indication_call env store requested pilotTold).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, indication requested pilotTold, hv,
        indication_exact requested pilotTold⟩
  · intro requested timePermits advised
    exact (availability_call env store requested timePermits advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, availability requested timePermits advised, hv,
        availability_exact requested timePermits advised⟩
  · intro practice emergency notifications localProcedure immediate
    exact (alarm_call env store practice emergency notifications localProcedure immediate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, alarm practice emergency notifications localProcedure immediate, hv,
        alarm_exact practice emergency notifications localProcedure immediate⟩
  · intro below operational
    exact (monitor_call env store below operational).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, monitor below operational, hv,
        monitor_exact below operational⟩
  · intro whenAlarm middle checked
    exact (visible_call env store whenAlarm middle checked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, visible whenAlarm middle checked, hv,
        visible_exact whenAlarm middle checked⟩
  · intro whenAlarm middle inner resolved clearedAt advised immediate
    exact (unreliable_call env store whenAlarm middle inner resolved clearedAt advised immediate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, unreliable whenAlarm middle inner resolved clearedAt advised immediate, hv,
        unreliable_exact whenAlarm middle inner resolved clearedAt advised immediate⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Equipment
