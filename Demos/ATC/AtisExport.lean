module

public import Demos.ATC.AtisVerified
public import Verified.Call
public import Demos.ATC.AtisProof

@[expose] public section

namespace Demos.ATC.Atis

open Wasm LeanExe.Pipeline


def letterCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (first last previous gap proposed : UInt64),
    let out := letter first last previous gap proposed
    Runs false env mod 2 store
      ([first, last, previous, gap, proposed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem letter_call : letterCall compiled.module := by
  intro env store first last previous gap proposed
  have h := compiled.letter.pure env store (first, last, previous, gap, proposed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def recordingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (starts ends exceptionApplies checked : UInt64),
    let out := recording starts ends exceptionApplies checked
    Runs false env mod 3 store
      ([starts, ends, exceptionApplies, checked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem recording_call : recordingCall compiled.module := by
  intro env store starts ends exceptionApplies checked
  have h := compiled.recording.pure env store (starts, ends, exceptionApplies, checked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def replaceMessageCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (newWeather worseBraking relevantChange replaced : UInt64),
    let out := replaceMessage newWeather worseBraking relevantChange replaced
    Runs false env mod 4 store
      ([newWeather, worseBraking, relevantChange, replaced].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem replaceMessage_call : replaceMessageCall compiled.module := by
  intro env store newWeather worseBraking relevantChange replaced
  have h := compiled.replaceMessage.pure env store (newWeather, worseBraking, relevantChange, replaced)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def updateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (allFrequencies known included : UInt64),
    let out := update allFrequencies known included
    Runs false env mod 5 store
      ([allFrequencies, known, included].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem update_call : updateCall compiled.module := by
  intro env store allFrequencies known included
  have h := compiled.update.pure env store (allFrequencies, known, included)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def confirmCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (correctCode asked : UInt64),
    let out := confirm correctCode asked
    Runs false env mod 6 store
      ([correctCode, asked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem confirm_call : confirmCall compiled.module := by
  intro env store correctCode asked
  have h := compiled.confirm.pure env store (correctCode, asked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def directCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (weather runway procedures notices conditions : UInt64),
    let out := direct weather runway procedures notices conditions
    Runs false env mod 7 store
      ([weather, runway, procedures, notices, conditions].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem direct_call : directCall compiled.module := by
  intro env store weather runway procedures notices conditions
  have h := compiled.direct.pure env store (weather, runway, procedures, notices, conditions)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def itemCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (directly rapid basic numbers acknowledged contained current changedBroadcast : UInt64),
    let out := item directly rapid basic numbers acknowledged contained current changedBroadcast
    Runs false env mod 8 store
      ([directly, rapid, basic, numbers, acknowledged, contained, current,
      changedBroadcast].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem item_call : itemCall compiled.module := by
  intro env store directly rapid basic numbers acknowledged contained current changedBroadcast
  have h := compiled.item.pure env store (directly, rapid, basic, numbers, acknowledged,
      contained, current, changedBroadcast)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def rapidChangeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (rapid announced : UInt64),
    let out := rapidChange rapid announced
    Runs false env mod 9 store
      ([rapid, announced].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem rapidChange_call : rapidChangeCall compiled.module := by
  intro env store rapid announced
  have h := compiled.rapidChange.pure env store (rapid, announced)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def skyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling visibility included : UInt64),
    let out := sky ceiling visibility included
    Runs false env mod 10 store
      ([ceiling, visibility, included].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem sky_call : skyCall compiled.module := by
  intro env store ceiling visibility included
  have h := compiled.sky.pure env store (ceiling, visibility, included)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def runwaysCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (arrival instrumentMatches landingNamed departureOnly differs departureNamed : UInt64),
    let out := runways arrival instrumentMatches landingNamed departureOnly differs departureNamed
    Runs false env mod 11 store
      ([arrival, instrumentMatches, landingNamed, departureOnly, differs,
      departureNamed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem runways_call : runwaysCall compiled.module := by
  intro env store arrival instrumentMatches landingNamed departureOnly differs departureNamed
  have h := compiled.runways.pure env store (arrival, instrumentMatches, landingNamed,
      departureOnly, differs, departureNamed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def shortenedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (temporary permanent days published warning word lengthFromNotice : UInt64),
    let out := shortened temporary permanent days published warning word lengthFromNotice
    Runs false env mod 12 store
      ([temporary, permanent, days, published, warning, word,
      lengthFromNotice].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem shortened_call : shortenedCall compiled.module := by
  intro env store temporary permanent days published warning word lengthFromNotice
  have h := compiled.shortened.pure env store (temporary, permanent, days, published, warning,
      word, lengthFromNotice)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def reminderCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (days manager noIncrease holdReminder acknowledgment : UInt64),
    let out := reminder days manager noIncrease holdReminder acknowledgment
    Runs false env mod 13 store
      ([days, manager, noIncrease, holdReminder, acknowledgment].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reminder_call : reminderCall compiled.module := by
  intro env store days manager noIncrease holdReminder acknowledgment
  have h := compiled.reminder.pure env store (days, manager, noIncrease, holdReminder, acknowledgment)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def issueInfoCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (identification utc wind weather remarks approach closures notices hazards shear : UInt64),
    let out := issueInfo identification utc wind weather remarks approach closures notices hazards shear
    Runs false env mod 14 store
      ([identification, utc, wind, weather, remarks, approach, closures, notices, hazards,
      shear].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem issueInfo_call : issueInfoCall compiled.module := by
  intro env store identification utc wind weather remarks approach closures notices hazards shear
  have h := compiled.issueInfo.pure env store (identification, utc, wind, weather, remarks,
      approach, closures, notices, hazards, shear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def illuminationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (elapsed timeAndPlace altitude color direction : UInt64),
    let out := illumination elapsed timeAndPlace altitude color direction
    Runs false env mod 15 store
      ([elapsed, timeAndPlace, altitude, color, direction].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem illumination_call : illuminationCall compiled.module := by
  intro env store elapsed timeAndPlace altitude color direction
  have h := compiled.illumination.pure env store (elapsed, timeAndPlace, altitude, color, direction)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alertCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (nature location source timeKnown timeGiven diversion : UInt64),
    let out := alert nature location source timeKnown timeGiven diversion
    Runs false env mod 16 store
      ([nature, location, source, timeKnown, timeGiven, diversion].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem alert_call : alertCall compiled.module := by
  intro env store nature location source timeKnown timeGiven diversion
  have h := compiled.alert.pure env store (nature, location, source, timeKnown, timeGiven, diversion)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "letter", 2), (0, "recording", 3),
      (0, "replaceMessage", 4), (0, "update", 5), (0, "confirm", 6), (0, "direct", 7),
      (0, "item", 8), (0, "rapidChange", 9), (0, "sky", 10), (0, "runways", 11),
      (0, "shortened", 12), (0, "reminder", 13), (0, "issueInfo", 14), (0, "illumination", 15),
      (0, "alert", 16),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "letter" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "recording" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "replaceMessage" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "update" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "confirm" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "direct" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "item" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "rapidChange" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "sky" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "runways" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "shortened" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reminder" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "issueInfo" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 10 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "illumination" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "alert" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    letterCall mod ∧ recordingCall mod ∧ replaceMessageCall mod ∧ updateCall mod ∧
      confirmCall mod ∧ directCall mod ∧ itemCall mod ∧ rapidChangeCall mod ∧ skyCall mod ∧
      runwaysCall mod ∧ shortenedCall mod ∧ reminderCall mod ∧ issueInfoCall mod ∧
      illuminationCall mod ∧ alertCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, letter_call, recording_call, replaceMessage_call, update_call,
      confirm_call, direct_call, item_call, rapidChange_call, sky_call, runways_call,
      shortened_call, reminder_call, issueInfo_call, illumination_call, alert_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (first last previous gap proposed : UInt64),
      Runs false env m 2 store
        ([first, last, previous, gap, proposed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ first ∧ first ≤ 26 ∧ 1 ≤ last ∧ last ≤ 26 ∧ 1 ≤ previous ∧ previous ≤ 26 ∧
              1 ≤ proposed ∧ proposed ≤ 26)
      (Letter first.toNat last.toNat previous.toNat gap.toNat proposed.toNat) r)) ∧
    (∀ (starts ends exceptionApplies checked : UInt64),
      Runs false env m 3 store
        ([starts, ends, exceptionApplies, checked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (starts ≤ 1 ∧ ends ≤ 1 ∧ exceptionApplies ≤ 1 ∧ checked ≤ 1)
      (Recording (starts = 1) (ends = 1) (exceptionApplies = 1) (checked = 1)) r)) ∧
    (∀ (newWeather worseBraking relevantChange replaced : UInt64),
      Runs false env m 4 store
        ([newWeather, worseBraking, relevantChange, replaced].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (newWeather ≤ 1 ∧ worseBraking ≤ 1 ∧ relevantChange ≤ 1 ∧ replaced ≤ 1)
      (ReplaceMessage (newWeather = 1) (worseBraking = 1) (relevantChange = 1) (replaced = 1)) r)) ∧
    (∀ (allFrequencies known included : UInt64),
      Runs false env m 5 store
        ([allFrequencies, known, included].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (allFrequencies ≤ 1 ∧ known ≤ 1 ∧ included ≤ 1)
      (Update (allFrequencies = 1) (known = 1) (included = 1)) r)) ∧
    (∀ (correctCode asked : UInt64),
      Runs false env m 6 store
        ([correctCode, asked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (correctCode ≤ 1 ∧ asked ≤ 1)
      (Confirm (correctCode = 1) (asked = 1)) r)) ∧
    (∀ (weather runway procedures notices conditions : UInt64),
      Runs false env m 7 store
        ([weather, runway, procedures, notices, conditions].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (weather ≤ 1 ∧ runway ≤ 1 ∧ procedures ≤ 1 ∧ notices ≤ 1 ∧ conditions ≤ 1)
      (Direct (weather = 1) (runway = 1) (procedures = 1) (notices = 1) (conditions = 1)) r)) ∧
    (∀ (directly rapid basic numbers acknowledged contained current changedBroadcast : UInt64),
      Runs false env m 8 store
        ([directly, rapid, basic, numbers, acknowledged, contained, current,
      changedBroadcast].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (directly ≤ 1 ∧ rapid ≤ 1 ∧ basic ≤ 1 ∧ numbers ≤ 1 ∧ acknowledged ≤ 1 ∧
              contained ≤ 1 ∧ current ≤ 1 ∧ changedBroadcast ≤ 1)
      (Item (directly = 1) (rapid = 1) (basic = 1) (numbers = 1) (acknowledged = 1) (contained =
              1) (current = 1) (changedBroadcast = 1)) r)) ∧
    (∀ (rapid announced : UInt64),
      Runs false env m 9 store
        ([rapid, announced].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (rapid ≤ 1 ∧ announced ≤ 1)
      (RapidChange (rapid = 1) (announced = 1)) r)) ∧
    (∀ (ceiling visibility included : UInt64),
      Runs false env m 10 store
        ([ceiling, visibility, included].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (included ≤ 1)
      (Sky ceiling.toNat visibility.toNat (included = 1)) r)) ∧
    (∀ (arrival instrumentMatches landingNamed departureOnly differs departureNamed : UInt64),
      Runs false env m 11 store
        ([arrival, instrumentMatches, landingNamed, departureOnly, differs,
      departureNamed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (arrival ≤ 1 ∧ instrumentMatches ≤ 1 ∧ landingNamed ≤ 1 ∧ departureOnly ≤ 1 ∧
              differs ≤ 1 ∧ departureNamed ≤ 1)
      (Runways (arrival = 1) (instrumentMatches = 1) (landingNamed = 1) (departureOnly = 1)
              (differs = 1) (departureNamed = 1)) r)) ∧
    (∀ (temporary permanent days published warning word lengthFromNotice : UInt64),
      Runs false env m 12 store
        ([temporary, permanent, days, published, warning, word, lengthFromNotice].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ warning ≤ 1 ∧ word ≤ 1 ∧
              lengthFromNotice ≤ 1)
      (Shortened (temporary = 1) (permanent = 1) days.toNat (published = 1) (warning = 1) (word
              = 1) (lengthFromNotice = 1)) r)) ∧
    (∀ (days manager noIncrease holdReminder acknowledgment : UInt64),
      Runs false env m 13 store
        ([days, manager, noIncrease, holdReminder, acknowledgment].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (manager ≤ 1 ∧ noIncrease ≤ 1 ∧ holdReminder ≤ 1 ∧ acknowledgment ≤ 1)
      (Reminder days.toNat (manager = 1) (noIncrease = 1) (holdReminder = 1) (acknowledgment =
              1)) r)) ∧
    (∀ (identification utc wind weather remarks approach closures notices hazards shear : UInt64),
      Runs false env m 14 store
        ([identification, utc, wind, weather, remarks, approach, closures, notices, hazards,
      shear].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (identification ≤ 1 ∧ utc ≤ 1 ∧ wind ≤ 1 ∧ weather ≤ 1 ∧ remarks ≤ 1 ∧ approach
              ≤ 1 ∧ closures ≤ 1 ∧ notices ≤ 1 ∧ hazards ≤ 1 ∧ shear ≤ 1)
      (IssueInfo (identification = 1) (utc = 1) (wind = 1) (weather = 1) (remarks = 1) (approach
              = 1) (closures = 1) (notices = 1) (hazards = 1) (shear = 1)) r)) ∧
    (∀ (elapsed timeAndPlace altitude color direction : UInt64),
      Runs false env m 15 store
        ([elapsed, timeAndPlace, altitude, color, direction].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (timeAndPlace ≤ 1 ∧ altitude ≤ 1 ∧ color ≤ 1 ∧ direction ≤ 1)
      (Illumination elapsed.toNat (timeAndPlace = 1) (altitude = 1) (color = 1) (direction = 1))
              r)) ∧
    (∀ (nature location source timeKnown timeGiven diversion : UInt64),
      Runs false env m 16 store
        ([nature, location, source, timeKnown, timeGiven, diversion].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (nature ≤ 1 ∧ location ≤ 1 ∧ source ≤ 1 ∧ timeKnown ≤ 1 ∧ timeGiven ≤ 1 ∧
              diversion ≤ 1)
      (Alert (nature = 1) (location = 1) (source = 1) (timeKnown = 1) (timeGiven = 1) (diversion
              = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro first last previous gap proposed
    exact (letter_call env store first last previous gap proposed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, letter first last previous gap proposed, hv,
        letter_exact first last previous gap proposed⟩
  · intro starts ends exceptionApplies checked
    exact (recording_call env store starts ends exceptionApplies checked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, recording starts ends exceptionApplies checked, hv,
        recording_exact starts ends exceptionApplies checked⟩
  · intro newWeather worseBraking relevantChange replaced
    exact (replaceMessage_call env store newWeather worseBraking relevantChange replaced).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, replaceMessage newWeather worseBraking relevantChange replaced, hv,
        replaceMessage_exact newWeather worseBraking relevantChange replaced⟩
  · intro allFrequencies known included
    exact (update_call env store allFrequencies known included).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, update allFrequencies known included, hv,
        update_exact allFrequencies known included⟩
  · intro correctCode asked
    exact (confirm_call env store correctCode asked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, confirm correctCode asked, hv,
        confirm_exact correctCode asked⟩
  · intro weather runway procedures notices conditions
    exact (direct_call env store weather runway procedures notices conditions).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, direct weather runway procedures notices conditions, hv,
        direct_exact weather runway procedures notices conditions⟩
  · intro directly rapid basic numbers acknowledged contained current changedBroadcast
    exact (item_call env store directly rapid basic numbers acknowledged contained current changedBroadcast).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      item directly rapid basic numbers acknowledged contained current changedBroadcast, hv,
        item_exact directly rapid basic numbers acknowledged contained current changedBroadcast⟩
  · intro rapid announced
    exact (rapidChange_call env store rapid announced).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, rapidChange rapid announced, hv,
        rapidChange_exact rapid announced⟩
  · intro ceiling visibility included
    exact (sky_call env store ceiling visibility included).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, sky ceiling visibility included, hv,
        sky_exact ceiling visibility included⟩
  · intro arrival instrumentMatches landingNamed departureOnly differs departureNamed
    exact (runways_call env store arrival instrumentMatches landingNamed departureOnly differs departureNamed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      runways arrival instrumentMatches landingNamed departureOnly differs departureNamed, hv,
        runways_exact arrival instrumentMatches landingNamed departureOnly differs departureNamed⟩
  · intro temporary permanent days published warning word lengthFromNotice
    exact (shortened_call env store temporary permanent days published warning word lengthFromNotice).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      shortened temporary permanent days published warning word lengthFromNotice, hv,
        shortened_exact temporary permanent days published warning word lengthFromNotice⟩
  · intro days manager noIncrease holdReminder acknowledgment
    exact (reminder_call env store days manager noIncrease holdReminder acknowledgment).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reminder days manager noIncrease holdReminder acknowledgment, hv,
        reminder_exact days manager noIncrease holdReminder acknowledgment⟩
  · intro identification utc wind weather remarks approach closures notices hazards shear
    exact (issueInfo_call env store identification utc wind weather remarks approach closures notices hazards shear).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      issueInfo identification utc wind weather remarks approach closures notices hazards shear,
      hv,
        issueInfo_exact identification utc wind weather remarks approach closures notices hazards shear⟩
  · intro elapsed timeAndPlace altitude color direction
    exact (illumination_call env store elapsed timeAndPlace altitude color direction).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, illumination elapsed timeAndPlace altitude color direction, hv,
        illumination_exact elapsed timeAndPlace altitude color direction⟩
  · intro nature location source timeKnown timeGiven diversion
    exact (alert_call env store nature location source timeKnown timeGiven diversion).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, alert nature location source timeKnown timeGiven diversion, hv,
        alert_exact nature location source timeKnown timeGiven diversion⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Atis
