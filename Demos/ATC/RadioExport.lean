module

public import Demos.ATC.RadioVerified
public import Verified.Call
public import Demos.ATC.RadioProof

@[expose] public section

namespace Demos.ATC.Radio

open Wasm LeanExe.Pipeline


def destinationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (same guidance named functionGiven : UInt64),
    let out := destination same guidance named functionGiven
    Runs false env mod 2 store
      ([same, guidance, named, functionGiven].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem destination_call : destinationCall compiled.module := by
  intro env store same guidance named functionGiven
  have h := compiled.destination.pure env store (same, guidance, named, functionGiven)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def frequencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (form ground121 fss departureKnown localKnown : UInt64),
    let out := frequency form ground121 fss departureKnown localKnown
    Runs false env mod 3 store
      ([form, ground121, fss, departureKnown, localKnown].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem frequency_call : frequencyCall compiled.module := by
  intro env store form ground121 fss departureKnown localKnown
  have h := compiled.frequency.pure env store (form, ground121, fss, departureKnown, localKnown)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def timingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (immediate trigger : UInt64),
    let out := timing immediate trigger
    Runs false env mod 4 store
      ([immediate, trigger].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem timing_call : timingCall compiled.module := by
  intro env store immediate trigger
  have h := compiled.timing.pure env store (immediate, trigger)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def voiceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (eram audio indicationCurrent : UInt64),
    let out := voice eram audio indicationCurrent
    Runs false env mod 5 store
      ([eram, audio, indicationCurrent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem voice_call : voiceCall compiled.module := by
  intro env store eram audio indicationCurrent
  have h := compiled.voice.pure env store (eram, audio, indicationCurrent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def monitorCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (onGround advantage coordinated : UInt64),
    let out := monitor onGround advantage coordinated
    Runs false env mod 6 store
      ([onGround, advantage, coordinated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem monitor_call : monitorCall compiled.module := by
  intro env store onGround advantage coordinated
  have h := compiled.monitor.pure env store (onGround, advantage, coordinated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def retainedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (multiple stays identified myFrequency fullFrequency : UInt64),
    let out := retained multiple stays identified myFrequency fullFrequency
    Runs false env mod 7 store
      ([multiple, stays, identified, myFrequency, fullFrequency].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem retained_call : retainedCall compiled.module := by
  intro env store multiple stays identified myFrequency fullFrequency
  have h := compiled.retained.pure env store (multiple, stays, identified, myFrequency, fullFrequency)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def relayCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (single phase change needed possible relayed : UInt64),
    let out := relay single phase change needed possible relayed
    Runs false env mod 8 store
      ([single, phase, change, needed, possible, relayed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem relay_call : relayCall compiled.module := by
  intro env store single phase change needed possible relayed
  have h := compiled.relay.pure env store (single, phase, change, needed, possible, relayed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def remainCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (retain expects remainWords : UInt64),
    let out := remain retain expects remainWords
    Runs false env mod 9 store
      ([retain, expects, remainWords].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem remain_call : remainCall compiled.module := by
  intro env store retain expects remainWords
  have h := compiled.remain.pure env store (retain, expects, remainWords)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def responseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (acknowledged hold readsBack correct identified : UInt64),
    let out := response acknowledged hold readsBack correct identified
    Runs false env mod 10 store
      ([acknowledged, hold, readsBack, correct, identified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem response_call : responseCall compiled.module := by
  intro env store acknowledged hold readsBack correct identified
  have h := compiled.response.pure env store (acknowledged, hold, readsBack, correct, identified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def messageCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (initial aircraft unit inOrder overDue replyObvious overSent : UInt64),
    let out := message initial aircraft unit inOrder overDue replyObvious overSent
    Runs false env mod 11 store
      ([initial, aircraft, unit, inOrder, overDue, replyObvious,
      overSent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem message_call : messageCall compiled.module := by
  intro env store initial aircraft unit inOrder overDue replyObvious overSent
  have h := compiled.message.pure env store (initial, aircraft, unit, inOrder, overDue,
      replyObvious, overSent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def immediateMessageCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (short assured : UInt64),
    let out := immediateMessage short assured
    Runs false env mod 12 store
      ([short, assured].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem immediateMessage_call : immediateMessageCall compiled.module := by
  intro env store short assured
  have h := compiled.immediateMessage.pure env store (short, assured)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def abbreviationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (usCivilRegistration established similar prefixAndLastThree : UInt64),
    let out := abbreviation usCivilRegistration established similar prefixAndLastThree
    Runs false env mod 13 store
      ([usCivilRegistration, established, similar, prefixAndLastThree].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem abbreviation_call : abbreviationCall compiled.module := by
  intro env store usCivilRegistration established similar prefixAndLastThree
  have h := compiled.abbreviation.pure env store (usCivilRegistration, established, similar,
      prefixAndLastThree)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def weightCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (category exceptionApplies spoken : UInt64),
    let out := weight category exceptionApplies spoken
    Runs false env mod 14 store
      ([category, exceptionApplies, spoken].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem weight_call : weightCall compiled.module := by
  intro env store category exceptionApplies spoken
  have h := compiled.weight.pure env store (category, exceptionApplies, spoken)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def distinguishCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (full emphasis callSigns repeated pilotsAdvised : UInt64),
    let out := distinguish full emphasis callSigns repeated pilotsAdvised
    Runs false env mod 15 store
      ([full, emphasis, callSigns, repeated, pilotsAdvised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem distinguish_call : distinguishCall compiled.module := by
  intro env store full emphasis callSigns repeated pilotsAdvised
  have h := compiled.distinguish.pure env store (full, emphasis, callSigns, repeated, pilotsAdvised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def supervisorCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (duplicate similar simultaneous notified : UInt64),
    let out := supervisor duplicate similar simultaneous notified
    Runs false env mod 16 store
      ([duplicate, similar, simultaneous, notified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem supervisor_call : supervisorCall compiled.module := by
  intro env store duplicate similar simultaneous notified
  have h := compiled.supervisor.pure env store (duplicate, similar, simultaneous, notified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def identityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (established similar matchesInitial correct : UInt64),
    let out := identity established similar matchesInitial correct
    Runs false env mod 17 store
      ([established, similar, matchesInitial, correct].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem identity_call : identityCall compiled.module := by
  intro env store established similar matchesInitial correct
  have h := compiled.identity.pure env store (established, similar, matchesInitial, correct)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def registrationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (prefixCode usedByPilot phonetic : UInt64),
    let out := registration prefixCode usedByPilot phonetic
    Runs false env mod 18 store
      ([prefixCode, usedByPilot, phonetic].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem registration_call : registrationCall compiled.module := by
  intro env store prefixCode usedByPilot phonetic
  have h := compiled.registration.pure env store (prefixCode, usedByPilot, phonetic)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def carrierCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (foreignFlight telephony correctNumber form clarity pilotDigits : UInt64),
    let out := carrier foreignFlight telephony correctNumber form clarity pilotDigits
    Runs false env mod 19 store
      ([foreignFlight, telephony, correctNumber, form, clarity,
      pilotDigits].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem carrier_call : carrierCall compiled.module := by
  intro env store foreignFlight telephony correctNumber form clarity pilotDigits
  have h := compiled.carrier.pure env store (foreignFlight, telephony, correctNumber, form,
      clarity, pilotDigits)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def foreignRegistryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (full placeholder mistakenPrefix : UInt64),
    let out := foreignRegistry full placeholder mistakenPrefix
    Runs false env mod 20 store
      ([full, placeholder, mistakenPrefix].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem foreignRegistry_call : foreignRegistryCall compiled.module := by
  intro env store full placeholder mistakenPrefix
  have h := compiled.foreignRegistry.pure env store (full, placeholder, mistakenPrefix)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def foreignServiceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (listed telephony flightDigits countryService separate : UInt64),
    let out := foreignService listed telephony flightDigits countryService separate
    Runs false env mod 21 store
      ([listed, telephony, flightDigits, countryService, separate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem foreignService_call : foreignServiceCall compiled.module := by
  intro env store listed telephony flightDigits countryService separate
  have h := compiled.foreignService.pure env store (listed, telephony, flightDigits,
      countryService, separate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def taxiIdCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (initial usedByPilot tango number : UInt64),
    let out := taxiId initial usedByPilot tango number
    Runs false env mod 22 store
      ([initial, usedByPilot, tango, number].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxiId_call : taxiIdCall compiled.module := by
  intro env store initial usedByPilot tango number
  have h := compiled.taxiId.pure env store (initial, usedByPilot, tango, number)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ambulanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (carrierFlight usedByPilot medevac groupNumber registrationSpoken : UInt64),
    let out := ambulance carrierFlight usedByPilot medevac groupNumber registrationSpoken
    Runs false env mod 23 store
      ([carrierFlight, usedByPilot, medevac, groupNumber,
      registrationSpoken].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ambulance_call : ambulanceCall compiled.module := by
  intro env store carrierFlight usedByPilot medevac groupNumber registrationSpoken
  have h := compiled.ambulance.pure env store (carrierFlight, usedByPilot, medevac, groupNumber,
      registrationSpoken)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pilotNameCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (special emergency : UInt64),
    let out := pilotName special emergency
    Runs false env mod 24 store
      ([special, emergency].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pilotName_call : pilotNameCall compiled.module := by
  intro env store special emergency
  have h := compiled.pilotName.pure env store (special, emergency)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def assignmentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (coordinator towerSeparation towerFlows coordinatorFlows : UInt64),
    let out := assignment coordinator towerSeparation towerFlows coordinatorFlows
    Runs false env mod 25 store
      ([coordinator, towerSeparation, towerFlows, coordinatorFlows].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem assignment_call : assignmentCall compiled.module := by
  intro env store coordinator towerSeparation towerFlows coordinatorFlows
  have h := compiled.assignment.pure env store (coordinator, towerSeparation, towerFlows, coordinatorFlows)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def associateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (acted immediate : UInt64),
    let out := associate acted immediate
    Runs false env mod 26 store
      ([acted, immediate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem associate_call : associateCall compiled.module := by
  intro env store acted immediate
  have h := compiled.associate.pure env store (acted, immediate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def markingsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (computerDue computerDone stripDue stripDone : UInt64),
    let out := markings computerDue computerDone stripDue stripDone
    Runs false env mod 27 store
      ([computerDue, computerDone, stripDue, stripDone].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem markings_call : markingsCall compiled.module := by
  intro env store computerDue computerDone stripDue stripDone
  have h := compiled.markings.pure env store (computerDue, computerDone, stripDue, stripDone)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "destination", 2), (0, "frequency", 3),
      (0, "timing", 4), (0, "voice", 5), (0, "monitor", 6), (0, "retained", 7), (0, "relay", 8),
      (0, "remain", 9), (0, "response", 10), (0, "message", 11), (0, "immediateMessage", 12),
      (0, "abbreviation", 13), (0, "weight", 14), (0, "distinguish", 15), (0, "supervisor", 16),
      (0, "identity", 17), (0, "registration", 18), (0, "carrier", 19),
      (0, "foreignRegistry", 20), (0, "foreignService", 21), (0, "taxiId", 22),
      (0, "ambulance", 23), (0, "pilotName", 24), (0, "assignment", 25), (0, "associate", 26),
      (0, "markings", 27),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "destination" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "frequency" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "timing" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "voice" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "monitor" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "retained" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "relay" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "remain" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "response" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "message" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "immediateMessage" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "abbreviation" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "weight" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "distinguish" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "supervisor" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "identity" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "registration" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "carrier" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "foreignRegistry" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "foreignService" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "taxiId" = some 22 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ambulance" = some 23 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pilotName" = some 24 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[24]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "assignment" = some 25 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "associate" = some 26 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "markings" = some 27 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[27]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    destinationCall mod ∧ frequencyCall mod ∧ timingCall mod ∧ voiceCall mod ∧ monitorCall mod ∧
      retainedCall mod ∧ relayCall mod ∧ remainCall mod ∧ responseCall mod ∧ messageCall mod ∧
      immediateMessageCall mod ∧ abbreviationCall mod ∧ weightCall mod ∧ distinguishCall mod ∧
      supervisorCall mod ∧ identityCall mod ∧ registrationCall mod ∧ carrierCall mod ∧
      foreignRegistryCall mod ∧ foreignServiceCall mod ∧ taxiIdCall mod ∧ ambulanceCall mod ∧
      pilotNameCall mod ∧ assignmentCall mod ∧ associateCall mod ∧ markingsCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, destination_call, frequency_call, timing_call, voice_call, monitor_call,
      retained_call, relay_call, remain_call, response_call, message_call,
      immediateMessage_call, abbreviation_call, weight_call, distinguish_call, supervisor_call,
      identity_call, registration_call, carrier_call, foreignRegistry_call, foreignService_call,
      taxiId_call, ambulance_call, pilotName_call, assignment_call, associate_call,
      markings_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (same guidance named functionGiven : UInt64),
      Runs false env m 2 store
        ([same, guidance, named, functionGiven].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (same ≤ 1 ∧ guidance ≤ 1 ∧ named ≤ 1 ∧ functionGiven ≤ 1)
      (Destination (same = 1) (guidance = 1) (named = 1) (functionGiven = 1)) r)) ∧
    (∀ (form ground121 fss departureKnown localKnown : UInt64),
      Runs false env m 3 store
        ([form, ground121, fss, departureKnown, localKnown].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ form ∧ form ≤ 3 ∧ ground121 ≤ 1 ∧ fss ≤ 1 ∧ departureKnown ≤ 1 ∧
              localKnown ≤ 1)
      (Frequency form.toNat (ground121 = 1) (fss = 1) (departureKnown = 1) (localKnown = 1)) r)) ∧
    (∀ (immediate trigger : UInt64),
      Runs false env m 4 store
        ([immediate, trigger].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (immediate ≤ 1 ∧ trigger ≤ 1)
      (Timing (immediate = 1) (trigger = 1)) r)) ∧
    (∀ (eram audio indicationCurrent : UInt64),
      Runs false env m 5 store
        ([eram, audio, indicationCurrent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (eram ≤ 1 ∧ audio ≤ 1 ∧ indicationCurrent ≤ 1)
      (Voice (eram = 1) (audio = 1) (indicationCurrent = 1)) r)) ∧
    (∀ (onGround advantage coordinated : UInt64),
      Runs false env m 6 store
        ([onGround, advantage, coordinated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (onGround ≤ 1 ∧ advantage ≤ 1 ∧ coordinated ≤ 1)
      (Monitor (onGround = 1) (advantage = 1) (coordinated = 1)) r)) ∧
    (∀ (multiple stays identified myFrequency fullFrequency : UInt64),
      Runs false env m 7 store
        ([multiple, stays, identified, myFrequency, fullFrequency].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (multiple ≤ 1 ∧ stays ≤ 1 ∧ identified ≤ 1 ∧ myFrequency ≤ 1 ∧ fullFrequency ≤
              1)
      (Retained (multiple = 1) (stays = 1) (identified = 1) (myFrequency = 1) (fullFrequency =
              1)) r)) ∧
    (∀ (single phase change needed possible relayed : UInt64),
      Runs false env m 8 store
        ([single, phase, change, needed, possible, relayed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (single ≤ 1 ∧ phase ≤ 1 ∧ change ≤ 1 ∧ needed ≤ 1 ∧ possible ≤ 1 ∧ relayed ≤ 1)
      (Relay (single = 1) (phase = 1) (change = 1) (needed = 1) (possible = 1) (relayed = 1)) r)) ∧
    (∀ (retain expects remainWords : UInt64),
      Runs false env m 9 store
        ([retain, expects, remainWords].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (retain ≤ 1 ∧ expects ≤ 1 ∧ remainWords ≤ 1)
      (Remain (retain = 1) (expects = 1) (remainWords = 1)) r)) ∧
    (∀ (acknowledged hold readsBack correct identified : UInt64),
      Runs false env m 10 store
        ([acknowledged, hold, readsBack, correct, identified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (acknowledged ≤ 1 ∧ hold ≤ 1 ∧ readsBack ≤ 1 ∧ correct ≤ 1 ∧ identified ≤ 1)
      (Response (acknowledged = 1) (hold = 1) (readsBack = 1) (correct = 1) (identified = 1)) r)) ∧
    (∀ (initial aircraft unit inOrder overDue replyObvious overSent : UInt64),
      Runs false env m 11 store
        ([initial, aircraft, unit, inOrder, overDue, replyObvious, overSent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (initial ≤ 1 ∧ aircraft ≤ 1 ∧ unit ≤ 1 ∧ inOrder ≤ 1 ∧ overDue ≤ 1 ∧
              replyObvious ≤ 1 ∧ overSent ≤ 1)
      (Message (initial = 1) (aircraft = 1) (unit = 1) (inOrder = 1) (overDue = 1) (replyObvious
              = 1) (overSent = 1)) r)) ∧
    (∀ (short assured : UInt64),
      Runs false env m 12 store
        ([short, assured].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (short ≤ 1 ∧ assured ≤ 1)
      (ImmediateMessage (short = 1) (assured = 1)) r)) ∧
    (∀ (usCivilRegistration established similar prefixAndLastThree : UInt64),
      Runs false env m 13 store
        ([usCivilRegistration, established, similar, prefixAndLastThree].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (usCivilRegistration ≤ 1 ∧ established ≤ 1 ∧ similar ≤ 1 ∧ prefixAndLastThree ≤
              1)
      (Abbreviation (usCivilRegistration = 1) (established = 1) (similar = 1)
              (prefixAndLastThree = 1)) r)) ∧
    (∀ (category exceptionApplies spoken : UInt64),
      Runs false env m 14 store
        ([category, exceptionApplies, spoken].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ category ∧ category ≤ 3 ∧ exceptionApplies ≤ 1 ∧ 1 ≤ spoken ∧ spoken ≤ 3)
      (Weight category.toNat (exceptionApplies = 1) spoken.toNat) r)) ∧
    (∀ (full emphasis callSigns repeated pilotsAdvised : UInt64),
      Runs false env m 15 store
        ([full, emphasis, callSigns, repeated, pilotsAdvised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (full ≤ 1 ∧ emphasis ≤ 1 ∧ callSigns ≤ 1 ∧ repeated ≤ 1 ∧ pilotsAdvised ≤ 1)
      (Distinguish (full = 1) (emphasis = 1) (callSigns = 1) (repeated = 1) (pilotsAdvised = 1))
              r)) ∧
    (∀ (duplicate similar simultaneous notified : UInt64),
      Runs false env m 16 store
        ([duplicate, similar, simultaneous, notified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (duplicate ≤ 1 ∧ similar ≤ 1 ∧ simultaneous ≤ 1 ∧ notified ≤ 1)
      (Supervisor (duplicate = 1) (similar = 1) (simultaneous = 1) (notified = 1)) r)) ∧
    (∀ (established similar matchesInitial correct : UInt64),
      Runs false env m 17 store
        ([established, similar, matchesInitial, correct].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (established ≤ 1 ∧ similar ≤ 1 ∧ matchesInitial ≤ 1 ∧ correct ≤ 1)
      (Identity (established = 1) (similar = 1) (matchesInitial = 1) (correct = 1)) r)) ∧
    (∀ (prefixCode usedByPilot phonetic : UInt64),
      Runs false env m 18 store
        ([prefixCode, usedByPilot, phonetic].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ prefixCode ∧ prefixCode ≤ 3 ∧ usedByPilot ≤ 1 ∧ phonetic ≤ 1)
      (Registration prefixCode.toNat (usedByPilot = 1) (phonetic = 1)) r)) ∧
    (∀ (foreignFlight telephony correctNumber form clarity pilotDigits : UInt64),
      Runs false env m 19 store
        ([foreignFlight, telephony, correctNumber, form, clarity, pilotDigits].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (foreignFlight ≤ 1 ∧ telephony ≤ 1 ∧ correctNumber ≤ 1 ∧ 1 ≤ form ∧ form ≤ 3 ∧
              clarity ≤ 1 ∧ pilotDigits ≤ 1)
      (Carrier (foreignFlight = 1) (telephony = 1) (correctNumber = 1) form.toNat (clarity = 1)
              (pilotDigits = 1)) r)) ∧
    (∀ (full placeholder mistakenPrefix : UInt64),
      Runs false env m 20 store
        ([full, placeholder, mistakenPrefix].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (full ≤ 1 ∧ placeholder ≤ 1 ∧ mistakenPrefix ≤ 1)
      (ForeignRegistry (full = 1) (placeholder = 1) (mistakenPrefix = 1)) r)) ∧
    (∀ (listed telephony flightDigits countryService separate : UInt64),
      Runs false env m 21 store
        ([listed, telephony, flightDigits, countryService, separate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (listed ≤ 1 ∧ telephony ≤ 1 ∧ flightDigits ≤ 1 ∧ countryService ≤ 1 ∧ separate
              ≤ 1)
      (ForeignService (listed = 1) (telephony = 1) (flightDigits = 1) (countryService = 1)
              (separate = 1)) r)) ∧
    (∀ (initial usedByPilot tango number : UInt64),
      Runs false env m 22 store
        ([initial, usedByPilot, tango, number].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (initial ≤ 1 ∧ usedByPilot ≤ 1 ∧ tango ≤ 1 ∧ number ≤ 1)
      (TaxiId (initial = 1) (usedByPilot = 1) (tango = 1) (number = 1)) r)) ∧
    (∀ (carrierFlight usedByPilot medevac groupNumber registrationSpoken : UInt64),
      Runs false env m 23 store
        ([carrierFlight, usedByPilot, medevac, groupNumber, registrationSpoken].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (carrierFlight ≤ 1 ∧ usedByPilot ≤ 1 ∧ medevac ≤ 1 ∧ groupNumber ≤ 1 ∧
              registrationSpoken ≤ 1)
      (Ambulance (carrierFlight = 1) (usedByPilot = 1) (medevac = 1) (groupNumber = 1)
              (registrationSpoken = 1)) r)) ∧
    (∀ (special emergency : UInt64),
      Runs false env m 24 store
        ([special, emergency].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (special ≤ 1 ∧ emergency ≤ 1)
      (PilotName (special = 1) (emergency = 1)) r)) ∧
    (∀ (coordinator towerSeparation towerFlows coordinatorFlows : UInt64),
      Runs false env m 25 store
        ([coordinator, towerSeparation, towerFlows, coordinatorFlows].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (coordinator ≤ 1 ∧ towerSeparation ≤ 1 ∧ towerFlows ≤ 1 ∧ coordinatorFlows ≤ 1)
      (Assignment (coordinator = 1) (towerSeparation = 1) (towerFlows = 1) (coordinatorFlows =
              1)) r)) ∧
    (∀ (acted immediate : UInt64),
      Runs false env m 26 store
        ([acted, immediate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (acted ≤ 1 ∧ immediate ≤ 1)
      (Associate (acted = 1) (immediate = 1)) r)) ∧
    (∀ (computerDue computerDone stripDue stripDone : UInt64),
      Runs false env m 27 store
        ([computerDue, computerDone, stripDue, stripDone].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (computerDue ≤ 1 ∧ computerDone ≤ 1 ∧ stripDue ≤ 1 ∧ stripDone ≤ 1)
      (Markings (computerDue = 1) (computerDone = 1) (stripDue = 1) (stripDone = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro same guidance named functionGiven
    exact (destination_call env store same guidance named functionGiven).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, destination same guidance named functionGiven, hv,
        destination_exact same guidance named functionGiven⟩
  · intro form ground121 fss departureKnown localKnown
    exact (frequency_call env store form ground121 fss departureKnown localKnown).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, frequency form ground121 fss departureKnown localKnown, hv,
        frequency_exact form ground121 fss departureKnown localKnown⟩
  · intro immediate trigger
    exact (timing_call env store immediate trigger).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, timing immediate trigger, hv,
        timing_exact immediate trigger⟩
  · intro eram audio indicationCurrent
    exact (voice_call env store eram audio indicationCurrent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, voice eram audio indicationCurrent, hv,
        voice_exact eram audio indicationCurrent⟩
  · intro onGround advantage coordinated
    exact (monitor_call env store onGround advantage coordinated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, monitor onGround advantage coordinated, hv,
        monitor_exact onGround advantage coordinated⟩
  · intro multiple stays identified myFrequency fullFrequency
    exact (retained_call env store multiple stays identified myFrequency fullFrequency).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, retained multiple stays identified myFrequency fullFrequency, hv,
        retained_exact multiple stays identified myFrequency fullFrequency⟩
  · intro single phase change needed possible relayed
    exact (relay_call env store single phase change needed possible relayed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, relay single phase change needed possible relayed, hv,
        relay_exact single phase change needed possible relayed⟩
  · intro retain expects remainWords
    exact (remain_call env store retain expects remainWords).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, remain retain expects remainWords, hv,
        remain_exact retain expects remainWords⟩
  · intro acknowledged hold readsBack correct identified
    exact (response_call env store acknowledged hold readsBack correct identified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, response acknowledged hold readsBack correct identified, hv,
        response_exact acknowledged hold readsBack correct identified⟩
  · intro initial aircraft unit inOrder overDue replyObvious overSent
    exact (message_call env store initial aircraft unit inOrder overDue replyObvious overSent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, message initial aircraft unit inOrder overDue replyObvious overSent, hv,
        message_exact initial aircraft unit inOrder overDue replyObvious overSent⟩
  · intro short assured
    exact (immediateMessage_call env store short assured).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, immediateMessage short assured, hv,
        immediateMessage_exact short assured⟩
  · intro usCivilRegistration established similar prefixAndLastThree
    exact (abbreviation_call env store usCivilRegistration established similar prefixAndLastThree).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, abbreviation usCivilRegistration established similar prefixAndLastThree, hv,
        abbreviation_exact usCivilRegistration established similar prefixAndLastThree⟩
  · intro category exceptionApplies spoken
    exact (weight_call env store category exceptionApplies spoken).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, weight category exceptionApplies spoken, hv,
        weight_exact category exceptionApplies spoken⟩
  · intro full emphasis callSigns repeated pilotsAdvised
    exact (distinguish_call env store full emphasis callSigns repeated pilotsAdvised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, distinguish full emphasis callSigns repeated pilotsAdvised, hv,
        distinguish_exact full emphasis callSigns repeated pilotsAdvised⟩
  · intro duplicate similar simultaneous notified
    exact (supervisor_call env store duplicate similar simultaneous notified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, supervisor duplicate similar simultaneous notified, hv,
        supervisor_exact duplicate similar simultaneous notified⟩
  · intro established similar matchesInitial correct
    exact (identity_call env store established similar matchesInitial correct).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, identity established similar matchesInitial correct, hv,
        identity_exact established similar matchesInitial correct⟩
  · intro prefixCode usedByPilot phonetic
    exact (registration_call env store prefixCode usedByPilot phonetic).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, registration prefixCode usedByPilot phonetic, hv,
        registration_exact prefixCode usedByPilot phonetic⟩
  · intro foreignFlight telephony correctNumber form clarity pilotDigits
    exact (carrier_call env store foreignFlight telephony correctNumber form clarity pilotDigits).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, carrier foreignFlight telephony correctNumber form clarity pilotDigits, hv,
        carrier_exact foreignFlight telephony correctNumber form clarity pilotDigits⟩
  · intro full placeholder mistakenPrefix
    exact (foreignRegistry_call env store full placeholder mistakenPrefix).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, foreignRegistry full placeholder mistakenPrefix, hv,
        foreignRegistry_exact full placeholder mistakenPrefix⟩
  · intro listed telephony flightDigits countryService separate
    exact (foreignService_call env store listed telephony flightDigits countryService separate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, foreignService listed telephony flightDigits countryService separate, hv,
        foreignService_exact listed telephony flightDigits countryService separate⟩
  · intro initial usedByPilot tango number
    exact (taxiId_call env store initial usedByPilot tango number).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, taxiId initial usedByPilot tango number, hv,
        taxiId_exact initial usedByPilot tango number⟩
  · intro carrierFlight usedByPilot medevac groupNumber registrationSpoken
    exact (ambulance_call env store carrierFlight usedByPilot medevac groupNumber registrationSpoken).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      ambulance carrierFlight usedByPilot medevac groupNumber registrationSpoken, hv,
        ambulance_exact carrierFlight usedByPilot medevac groupNumber registrationSpoken⟩
  · intro special emergency
    exact (pilotName_call env store special emergency).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pilotName special emergency, hv,
        pilotName_exact special emergency⟩
  · intro coordinator towerSeparation towerFlows coordinatorFlows
    exact (assignment_call env store coordinator towerSeparation towerFlows coordinatorFlows).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, assignment coordinator towerSeparation towerFlows coordinatorFlows, hv,
        assignment_exact coordinator towerSeparation towerFlows coordinatorFlows⟩
  · intro acted immediate
    exact (associate_call env store acted immediate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, associate acted immediate, hv,
        associate_exact acted immediate⟩
  · intro computerDue computerDone stripDue stripDone
    exact (markings_call env store computerDue computerDone stripDue stripDone).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, markings computerDue computerDone stripDue stripDone, hv,
        markings_exact computerDue computerDone stripDue stripDone⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Radio
