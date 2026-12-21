module

public import Demos.ATC.SpecialVerified
public import Verified.Call
public import Demos.ATC.SpecialProof

@[expose] public section

namespace Demos.ATC.Special

open Wasm LeanExe.Pipeline


def taxiCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven : UInt64),
    let out := taxi mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven
    Runs false env mod 2 store
      ([mode, wheeled, required, groundTerms, hoverTerms, airTerms, route, destination,
      avoidance, heightNeeded, limitGiven].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxi_call : taxiCall compiled.module := by
  intro env store mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven
  have h := compiled.taxi.pure env store (mode, wheeled, required, groundTerms, hoverTerms,
      airTerms, route, destination, avoidance, heightNeeded, limitGiven)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def proximityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (small helicopter taxiing hover close : UInt64),
    let out := proximity small helicopter taxiing hover close
    Runs false env mod 3 store
      ([small, helicopter, taxiing, hover, close].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem proximity_call : proximityCall compiled.module := by
  intro env store small helicopter taxiing hover close
  have h := compiled.proximity.pure env store (small, helicopter, taxiing, hover, close)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def permissionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (movement authorized airport active diverse requested reasonable clearance ownRisk caution : UInt64),
    let out := permission movement authorized airport active diverse requested reasonable clearance ownRisk caution
    Runs false env mod 4 store
      ([movement, authorized, airport, active, diverse, requested, reasonable, clearance,
      ownRisk, caution].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem permission_call : permissionCall compiled.module := by
  intro env store movement authorized airport active diverse requested reasonable clearance ownRisk caution
  have h := compiled.permission.pure env store (movement, authorized, airport, active, diverse,
      requested, reasonable, clearance, ownRisk, caution)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def downwindCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tail agreed requested point direction : UInt64),
    let out := downwind tail agreed requested point direction
    Runs false env mod 5 store
      ([tail, agreed, requested, point, direction].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem downwind_call : downwindCall compiled.module := by
  intro env store tail agreed requested point direction
  have h := compiled.downwind.pure env store (tail, agreed, requested, point, direction)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def padCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (landing priorArrival stopped taxiedOff departedClear : UInt64),
    let out := pad landing priorArrival stopped taxiedOff departedClear
    Runs false env mod 6 store
      ([landing, priorArrival, stopped, taxiedOff, departedClear].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pad_call : padCall compiled.module := by
  intro env store landing priorArrival stopped taxiedOff departedClear
  have h := compiled.pad.pure env store (landing, priorArrival, stopped, taxiedOff, departedClear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def simultaneousCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (feet conflict markings instructed : UInt64),
    let out := simultaneous feet conflict markings instructed
    Runs false env mod 7 store
      ([feet, conflict, markings, instructed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem simultaneous_call : simultaneousCall compiled.module := by
  intro env store feet conflict markings instructed
  have h := compiled.simultaneous.pure env store (feet, conflict, markings, instructed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def waterDepartureCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lead following feet airborne beyond turned landmarks : UInt64),
    let out := waterDeparture lead following feet airborne beyond turned landmarks
    Runs false env mod 8 store
      ([lead, following, feet, airborne, beyond, turned, landmarks].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem waterDeparture_call : waterDepartureCall compiled.module := by
  intro env store lead following feet airborne beyond turned landmarks
  have h := compiled.waterDeparture.pure env store (lead, following, feet, airborne, beyond,
      turned, landmarks)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def waterArrivalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lead following feet landing landed clear day landmarks : UInt64),
    let out := waterArrival lead following feet landing landed clear day landmarks
    Runs false env mod 9 store
      ([lead, following, feet, landing, landed, clear, day, landmarks].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem waterArrival_call : waterArrivalCall compiled.module := by
  intro env store lead following feet landing landed clear day landmarks
  have h := compiled.waterArrival.pure env store (lead, following, feet, landing, landed, clear,
      day, landmarks)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "taxi", 2), (0, "proximity", 3), (0, "permission", 4),
      (0, "downwind", 5), (0, "pad", 6), (0, "simultaneous", 7), (0, "waterDeparture", 8),
      (0, "waterArrival", 9),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "taxi" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 11 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "proximity" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "permission" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 10 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "downwind" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pad" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "simultaneous" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "waterDeparture" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "waterArrival" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    taxiCall mod ∧ proximityCall mod ∧ permissionCall mod ∧ downwindCall mod ∧ padCall mod ∧
      simultaneousCall mod ∧ waterDepartureCall mod ∧ waterArrivalCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, compiled.validity.shape.start,
    compiled.initial, taxi_call, proximity_call, permission_call, downwind_call, pad_call,
      simultaneous_call, waterDeparture_call, waterArrival_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven : UInt64),
      Runs false env m 2 store
        ([mode, wheeled, required, groundTerms, hoverTerms, airTerms, route, destination,
      avoidance, heightNeeded, limitGiven].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ mode ∧ mode ≤ 3 ∧ wheeled ≤ 1 ∧ required ≤ 1 ∧ groundTerms ≤ 1 ∧
              hoverTerms ≤ 1 ∧ airTerms ≤ 1 ∧ route ≤ 1 ∧ destination ≤ 1 ∧ avoidance ≤ 1 ∧
              heightNeeded ≤ 1 ∧ limitGiven ≤ 1)
      (Taxi mode.toNat (wheeled = 1) (required = 1) (groundTerms = 1) (hoverTerms = 1) (airTerms
              = 1) (route = 1) (destination = 1) (avoidance = 1) (heightNeeded = 1) (limitGiven
              = 1)) r)) ∧
    (∀ (small helicopter taxiing hover close : UInt64),
      Runs false env m 3 store
        ([small, helicopter, taxiing, hover, close].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (small ≤ 1 ∧ helicopter ≤ 1 ∧ taxiing ≤ 1 ∧ hover ≤ 1 ∧ close ≤ 1)
      (Proximity (small = 1) (helicopter = 1) (taxiing = 1) (hover = 1) (close = 1)) r)) ∧
    (∀ (movement authorized airport active diverse requested reasonable clearance ownRisk caution : UInt64),
      Runs false env m 4 store
        ([movement, authorized, airport, active, diverse, requested, reasonable, clearance,
      ownRisk, caution].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (movement ≤ 1 ∧ authorized ≤ 1 ∧ airport ≤ 1 ∧ active ≤ 1 ∧ diverse ≤ 1 ∧
              requested ≤ 1 ∧ reasonable ≤ 1 ∧ clearance ≤ 1 ∧ ownRisk ≤ 1 ∧ caution ≤ 1)
      (Permission (movement = 1) (authorized = 1) (airport = 1) (active = 1) (diverse = 1)
              (requested = 1) (reasonable = 1) (clearance = 1) (ownRisk = 1) (caution = 1)) r)) ∧
    (∀ (tail agreed requested point direction : UInt64),
      Runs false env m 5 store
        ([tail, agreed, requested, point, direction].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (agreed ≤ 1 ∧ requested ≤ 1 ∧ point ≤ 1 ∧ direction ≤ 1)
      (Downwind tail.toNat (agreed = 1) (requested = 1) (point = 1) (direction = 1)) r)) ∧
    (∀ (landing priorArrival stopped taxiedOff departedClear : UInt64),
      Runs false env m 6 store
        ([landing, priorArrival, stopped, taxiedOff, departedClear].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (landing ≤ 1 ∧ priorArrival ≤ 1 ∧ stopped ≤ 1 ∧ taxiedOff ≤ 1 ∧ departedClear ≤
              1)
      (Pad (landing = 1) (priorArrival = 1) (stopped = 1) (taxiedOff = 1) (departedClear = 1)) r)) ∧
    (∀ (feet conflict markings instructed : UInt64),
      Runs false env m 7 store
        ([feet, conflict, markings, instructed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (conflict ≤ 1 ∧ markings ≤ 1 ∧ instructed ≤ 1)
      (Simultaneous feet.toNat (conflict = 1) (markings = 1) (instructed = 1)) r)) ∧
    (∀ (lead following feet airborne beyond turned landmarks : UInt64),
      Runs false env m 8 store
        ([lead, following, feet, airborne, beyond, turned, landmarks].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ airborne ≤ 1 ∧ beyond ≤
              1 ∧ turned ≤ 1 ∧ landmarks ≤ 1)
      (WaterDeparture lead.toNat following.toNat feet.toNat (airborne = 1) (beyond = 1) (turned
              = 1) (landmarks = 1)) r)) ∧
    (∀ (lead following feet landing landed clear day landmarks : UInt64),
      Runs false env m 9 store
        ([lead, following, feet, landing, landed, clear, day, landmarks].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ landing ≤ 1 ∧ landed ≤ 1
              ∧ clear ≤ 1 ∧ day ≤ 1 ∧ landmarks ≤ 1)
      (WaterArrival lead.toNat following.toNat feet.toNat (landing = 1) (landed = 1) (clear = 1)
              (day = 1) (landmarks = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven
    exact (taxi_call env store mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      taxi mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven,
      hv,
        taxi_exact mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded limitGiven⟩
  · intro small helicopter taxiing hover close
    exact (proximity_call env store small helicopter taxiing hover close).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, proximity small helicopter taxiing hover close, hv,
        proximity_exact small helicopter taxiing hover close⟩
  · intro movement authorized airport active diverse requested reasonable clearance ownRisk caution
    exact (permission_call env store movement authorized airport active diverse requested reasonable clearance ownRisk caution).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      permission movement authorized airport active diverse requested reasonable clearance ownRisk caution,
      hv,
        permission_exact movement authorized airport active diverse requested reasonable clearance ownRisk caution⟩
  · intro tail agreed requested point direction
    exact (downwind_call env store tail agreed requested point direction).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, downwind tail agreed requested point direction, hv,
        downwind_exact tail agreed requested point direction⟩
  · intro landing priorArrival stopped taxiedOff departedClear
    exact (pad_call env store landing priorArrival stopped taxiedOff departedClear).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pad landing priorArrival stopped taxiedOff departedClear, hv,
        pad_exact landing priorArrival stopped taxiedOff departedClear⟩
  · intro feet conflict markings instructed
    exact (simultaneous_call env store feet conflict markings instructed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, simultaneous feet conflict markings instructed, hv,
        simultaneous_exact feet conflict markings instructed⟩
  · intro lead following feet airborne beyond turned landmarks
    exact (waterDeparture_call env store lead following feet airborne beyond turned landmarks).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, waterDeparture lead following feet airborne beyond turned landmarks, hv,
        waterDeparture_exact lead following feet airborne beyond turned landmarks⟩
  · intro lead following feet landing landed clear day landmarks
    exact (waterArrival_call env store lead following feet landing landed clear day landmarks).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, waterArrival lead following feet landing landed clear day landmarks, hv,
        waterArrival_exact lead following feet landing landed clear day landmarks⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Special
