module

public import Demos.ATC.BriefingVerified
public import Verified.Call
public import Demos.ATC.BriefingProof

@[expose] public section

namespace Demos.ATC.Briefing

open Wasm LeanExe.Pipeline


def sourceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (instrument station millibars askedNearest : UInt64),
    let out := source instrument station millibars askedNearest
    Runs false env mod 2 store
      ([instrument, station, millibars, askedNearest].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem source_call : sourceCall compiled.module := by
  intro env store instrument station millibars askedNearest
  have h := compiled.source.pure env store (instrument, station, millibars, askedNearest)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def altimeterCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (military estimated labeled otherAirport identified : UInt64),
    let out := altimeter military estimated labeled otherAirport identified
    Runs false env mod 3 store
      ([military, estimated, labeled, otherAirport, identified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem altimeter_call : altimeterCall compiled.module := by
  intro env store military estimated labeled otherAirport identified
  have h := compiled.altimeter.pure env store (military, estimated, labeled, otherAirport, identified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outboundCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (specificRequest written scheduled givenSetting : UInt64),
    let out := outbound specificRequest written scheduled givenSetting
    Runs false env mod 4 store
      ([specificRequest, written, scheduled, givenSetting].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outbound_call : outboundCall compiled.module := by
  intro env store specificRequest written scheduled givenSetting
  have h := compiled.outbound.pure env store (specificRequest, written, scheduled, givenSetting)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inboundCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tower sequenced vectors timely : UInt64),
    let out := inbound tower sequenced vectors timely
    Runs false env mod 5 store
      ([tower, sequenced, vectors, timely].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inbound_call : inboundCall compiled.module := by
  intro env store tower sequenced vectors timely
  have h := compiled.inbound.pure env store (tower, sequenced, vectors, timely)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def fallingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (nonprecision rapid changes practical : UInt64),
    let out := falling nonprecision rapid changes practical
    Runs false env mod 6 store
      ([nonprecision, rapid, changes, practical].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem falling_call : fallingCall compiled.module := by
  intro env store nonprecision rapid changes practical
  have h := compiled.falling.pure env store (nonprecision, rapid, changes, practical)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def obtainCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (otherSource instructed : UInt64),
    let out := obtain otherSource instructed
    Runs false env mod 7 store
      ([otherSource, instructed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem obtain_call : obtainCall compiled.module := by
  intro env store otherSource instructed
  have h := compiled.obtain.pure env store (otherSource, instructed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def windSourceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (dial shear automated : UInt64),
    let out := windSource dial shear automated
    Runs false env mod 8 store
      ([dial, shear, automated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem windSource_call : windSourceCall compiled.module := by
  intro env store dial shear automated
  have h := compiled.windSource.pure env store (dial, shear, automated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def timeRequestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested provided : UInt64),
    let out := timeRequest requested provided
    Runs false env mod 9 store
      ([requested, provided].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem timeRequest_call : timeRequestCall compiled.module := by
  intro env store requested provided
  have h := compiled.timeRequest.pure env store (requested, provided)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outWeatherCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (official ifr belowVfr belowTakeoff ceiling visibility : UInt64),
    let out := outWeather official ifr belowVfr belowTakeoff ceiling visibility
    Runs false env mod 10 store
      ([official, ifr, belowVfr, belowTakeoff, ceiling, visibility].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outWeather_call : outWeatherCall compiled.module := by
  intro env store official ifr belowVfr belowTakeoff ceiling visibility
  have h := compiled.outWeather.pure env store (official, ifr, belowVfr, belowTakeoff, ceiling, visibility)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def densityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (usaf applicable advised : UInt64),
    let out := density usaf applicable advised
    Runs false env mod 11 store
      ([usaf, applicable, advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem density_call : densityCall compiled.module := by
  intro env store usaf applicable advised
  have h := compiled.density.pure env store (usaf, applicable, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def taxiRouteCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (specific concise understandable : UInt64),
    let out := taxiRoute specific concise understandable
    Runs false env mod 12 store
      ([specific, concise, understandable].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxiRoute_call : taxiRouteCall compiled.module := by
  intro env store specific concise understandable
  have h := compiled.taxiRoute.pure env store (specific, concise, understandable)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def shortNoticeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (arrival temporary permanent available reported numberAndWord : UInt64),
    let out := shortNotice arrival temporary permanent available reported numberAndWord
    Runs false env mod 13 store
      ([arrival, temporary, permanent, available, reported,
      numberAndWord].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem shortNotice_call : shortNoticeCall compiled.module := by
  intro env store arrival temporary permanent available reported numberAndWord
  have h := compiled.shortNotice.pure env store (arrival, temporary, permanent, available,
      reported, numberAndWord)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def gateTimeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable expected : UInt64),
    let out := gateTime applicable expected
    Runs false env mod 14 store
      ([applicable, expected].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem gateTime_call : gateTimeCall compiled.module := by
  intro env store applicable expected
  have h := compiled.gateTime.pure env store (applicable, expected)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def startupCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable engines ready : UInt64),
    let out := startup applicable engines ready
    Runs false env mod 15 store
      ([applicable, engines, ready].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem startup_call : startupCall compiled.module := by
  intro env store applicable engines ready
  have h := compiled.startup.pure env store (applicable, engines, ready)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def delayAreaCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable request room traffic approved : UInt64),
    let out := delayArea applicable request room traffic approved
    Runs false env mod 16 store
      ([applicable, request, room, traffic, approved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem delayArea_call : delayAreaCall compiled.module := by
  intro env store applicable request room traffic approved
  have h := compiled.delayArea.pure env store (applicable, request, room, traffic, approved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def endedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable allNotified : UInt64),
    let out := ended applicable allNotified
    Runs false env mod 17 store
      ([applicable, allNotified].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ended_call : endedCall compiled.module := by
  intro env store applicable allNotified
  have h := compiled.ended.pure env store (applicable, allNotified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def frequencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (sid published issued beacon : UInt64),
    let out := frequency sid published issued beacon
    Runs false env mod 18 store
      ([sid, published, issued, beacon].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem frequency_call : frequencyCall compiled.module := by
  intro env store sid published issued beacon
  have h := compiled.frequency.pure env store (sid, published, issued, beacon)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def milChangeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ifr militaryTurbine transportCargo change : UInt64),
    let out := milChange ifr militaryTurbine transportCargo change
    Runs false env mod 19 store
      ([ifr, militaryTurbine, transportCargo, change].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem milChange_call : milChangeCall compiled.module := by
  intro env store ifr militaryTurbine transportCargo change
  have h := compiled.milChange.pure env store (ifr, militaryTurbine, transportCargo, change)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def urgentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (canOverride departure emergency : UInt64),
    let out := urgent canOverride departure emergency
    Runs false env mod 20 store
      ([canOverride, departure, emergency].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem urgent_call : urgentCall compiled.module := by
  intro env store canOverride departure emergency
  have h := compiled.urgent.pure env store (canOverride, departure, emergency)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def formationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (usafTower ifr military transportCargo inFormation : UInt64),
    let out := formation usafTower ifr military transportCargo inFormation
    Runs false env mod 21 store
      ([usafTower, ifr, military, transportCargo, inFormation].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem formation_call : formationCall compiled.module := by
  intro env store usafTower ifr military transportCargo inFormation
  have h := compiled.formation.pure env store (usafTower, ifr, military, transportCargo, inFormation)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def contactCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (civil militaryTransportCargo aboutHalf further directed : UInt64),
    let out := contact civil militaryTransportCargo aboutHalf further directed
    Runs false env mod 22 store
      ([civil, militaryTransportCargo, aboutHalf, further, directed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem contact_call : contactCall compiled.module := by
  intro env store civil militaryTransportCargo aboutHalf further directed
  have h := compiled.contact.pure env store (civil, militaryTransportCargo, aboutHalf, further, directed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def radioCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (transportCargo height radioChange beaconChange : UInt64),
    let out := radio transportCargo height radioChange beaconChange
    Runs false env mod 23 store
      ([transportCargo, height, radioChange, beaconChange].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem radio_call : radioCall compiled.module := by
  intro env store transportCargo height radioChange beaconChange
  have h := compiled.radio.pure env store (transportCargo, height, radioChange, beaconChange)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def clearanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (runwayFirst cleared military wind : UInt64),
    let out := clearance runwayFirst cleared military wind
    Runs false env mod 24 store
      ([runwayFirst, cleared, military, wind].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem clearance_call : clearanceCall compiled.module := by
  intro env store runwayFirst cleared military wind
  have h := compiled.clearance.pure env store (runwayFirst, cleared, military, wind)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def finalTrafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (inRange differentFrequency departureAdvised arrivalAdvised : UInt64),
    let out := finalTraffic inRange differentFrequency departureAdvised arrivalAdvised
    Runs false env mod 25 store
      ([inRange, differentFrequency, departureAdvised, arrivalAdvised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem finalTraffic_call : finalTrafficCall compiled.module := by
  intro env store inRange differentFrequency departureAdvised arrivalAdvised
  have h := compiled.finalTraffic.pure env store (inRange, differentFrequency, departureAdvised,
      arrivalAdvised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def patternCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (leftCircle specific : UInt64),
    let out := pattern leftCircle specific
    Runs false env mod 26 store
      ([leftCircle, specific].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pattern_call : patternCall compiled.module := by
  intro env store leftCircle specific
  have h := compiled.pattern.pure env store (leftCircle, specific)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def extraInfoCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (due supplied : UInt64),
    let out := extraInfo due supplied
    Runs false env mod 27 store
      ([due, supplied].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem extraInfo_call : extraInfoCall compiled.module := by
  intro env store due supplied
  have h := compiled.extraInfo.pure env store (due, supplied)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def fixCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (leg prominent recognizable : UInt64),
    let out := fix leg prominent recognizable
    Runs false env mod 28 store
      ([leg, prominent, recognizable].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem fix_call : fixCall compiled.module := by
  intro env store leg prominent recognizable
  have h := compiled.fix.pure env store (leg, prominent, recognizable)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inWeatherCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceilingLow visibilityLow ceiling visibility : UInt64),
    let out := inWeather ceilingLow visibilityLow ceiling visibility
    Runs false env mod 29 store
      ([ceilingLow, visibilityLow, ceiling, visibility].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inWeather_call : inWeatherCall compiled.module := by
  intro env store ceilingLow visibilityLow ceiling visibility
  have h := compiled.inWeather.pure env store (ceilingLow, visibilityLow, ceiling, visibility)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def forwardInfoCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable agreement directive sent : UInt64),
    let out := forwardInfo applicable agreement directive sent
    Runs false env mod 30 store
      ([applicable, agreement, directive, sent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem forwardInfo_call : forwardInfoCall compiled.module := by
  intro env store applicable agreement directive sent
  have h := compiled.forwardInfo.pure env store (applicable, agreement, directive, sent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def changedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling visibility belowCircling differsAtis differsForwarded currentIssued : UInt64),
    let out := changed ceiling visibility belowCircling differsAtis differsForwarded currentIssued
    Runs false env mod 31 store
      ([ceiling, visibility, belowCircling, differsAtis, differsForwarded,
      currentIssued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem changed_call : changedCall compiled.module := by
  intro env store ceiling visibility belowCircling differsAtis differsForwarded currentIssued
  have h := compiled.changed.pure env store (ceiling, visibility, belowCircling, differsAtis,
      differsForwarded, currentIssued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "source", 2), (0, "altimeter", 3), (0, "outbound", 4),
      (0, "inbound", 5), (0, "falling", 6), (0, "obtain", 7), (0, "windSource", 8),
      (0, "timeRequest", 9), (0, "outWeather", 10), (0, "density", 11), (0, "taxiRoute", 12),
      (0, "shortNotice", 13), (0, "gateTime", 14), (0, "startup", 15), (0, "delayArea", 16),
      (0, "ended", 17), (0, "frequency", 18), (0, "milChange", 19), (0, "urgent", 20),
      (0, "formation", 21), (0, "contact", 22), (0, "radio", 23), (0, "clearance", 24),
      (0, "finalTraffic", 25), (0, "pattern", 26), (0, "extraInfo", 27), (0, "fix", 28),
      (0, "inWeather", 29), (0, "forwardInfo", 30), (0, "changed", 31),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "source" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "altimeter" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outbound" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inbound" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "falling" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "obtain" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "windSource" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "timeRequest" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outWeather" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "density" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "taxiRoute" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "shortNotice" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "gateTime" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "startup" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "delayArea" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ended" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "frequency" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "milChange" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "urgent" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "formation" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "contact" = some 22 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "radio" = some 23 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "clearance" = some 24 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[24]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "finalTraffic" = some 25 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pattern" = some 26 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "extraInfo" = some 27 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[27]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "fix" = some 28 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[28]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inWeather" = some 29 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[29]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "forwardInfo" = some 30 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[30]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "changed" = some 31 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[31]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    sourceCall mod ∧ altimeterCall mod ∧ outboundCall mod ∧ inboundCall mod ∧ fallingCall mod ∧
      obtainCall mod ∧ windSourceCall mod ∧ timeRequestCall mod ∧ outWeatherCall mod ∧
      densityCall mod ∧ taxiRouteCall mod ∧ shortNoticeCall mod ∧ gateTimeCall mod ∧
      startupCall mod ∧ delayAreaCall mod ∧ endedCall mod ∧ frequencyCall mod ∧
      milChangeCall mod ∧ urgentCall mod ∧ formationCall mod ∧ contactCall mod ∧ radioCall mod ∧
      clearanceCall mod ∧ finalTrafficCall mod ∧ patternCall mod ∧ extraInfoCall mod ∧
      fixCall mod ∧ inWeatherCall mod ∧ forwardInfoCall mod ∧ changedCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, compiled.validity.shape.start,
    compiled.initial, source_call, altimeter_call, outbound_call, inbound_call, falling_call,
      obtain_call, windSource_call, timeRequest_call, outWeather_call, density_call,
      taxiRoute_call, shortNotice_call, gateTime_call, startup_call, delayArea_call, ended_call,
      frequency_call, milChange_call, urgent_call, formation_call, contact_call, radio_call,
      clearance_call, finalTraffic_call, pattern_call, extraInfo_call, fix_call, inWeather_call,
      forwardInfo_call, changed_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (instrument station millibars askedNearest : UInt64),
      Runs false env m 2 store
        ([instrument, station, millibars, askedNearest].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (instrument ≤ 1 ∧ station ≤ 1 ∧ millibars ≤ 1 ∧ askedNearest ≤ 1)
      (Source (instrument = 1) (station = 1) (millibars = 1) (askedNearest = 1)) r)) ∧
    (∀ (military estimated labeled otherAirport identified : UInt64),
      Runs false env m 3 store
        ([military, estimated, labeled, otherAirport, identified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (military ≤ 1 ∧ estimated ≤ 1 ∧ labeled ≤ 1 ∧ otherAirport ≤ 1 ∧ identified ≤
              1)
      (Altimeter (military = 1) (estimated = 1) (labeled = 1) (otherAirport = 1) (identified =
              1)) r)) ∧
    (∀ (specificRequest written scheduled givenSetting : UInt64),
      Runs false env m 4 store
        ([specificRequest, written, scheduled, givenSetting].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (specificRequest ≤ 1 ∧ written ≤ 1 ∧ scheduled ≤ 1 ∧ givenSetting ≤ 1)
      (Outbound (specificRequest = 1) (written = 1) (scheduled = 1) (givenSetting = 1)) r)) ∧
    (∀ (tower sequenced vectors timely : UInt64),
      Runs false env m 5 store
        ([tower, sequenced, vectors, timely].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (tower ≤ 1 ∧ sequenced ≤ 1 ∧ vectors ≤ 1 ∧ timely ≤ 1)
      (Inbound (tower = 1) (sequenced = 1) (vectors = 1) (timely = 1)) r)) ∧
    (∀ (nonprecision rapid changes practical : UInt64),
      Runs false env m 6 store
        ([nonprecision, rapid, changes, practical].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (nonprecision ≤ 1 ∧ rapid ≤ 1 ∧ changes ≤ 1 ∧ practical ≤ 1)
      (Falling (nonprecision = 1) (rapid = 1) (changes = 1) (practical = 1)) r)) ∧
    (∀ (otherSource instructed : UInt64),
      Runs false env m 7 store
        ([otherSource, instructed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (otherSource ≤ 1 ∧ instructed ≤ 1)
      (Obtain (otherSource = 1) (instructed = 1)) r)) ∧
    (∀ (dial shear automated : UInt64),
      Runs false env m 8 store
        ([dial, shear, automated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (dial ≤ 1 ∧ shear ≤ 1 ∧ automated ≤ 1)
      (WindSource (dial = 1) (shear = 1) (automated = 1)) r)) ∧
    (∀ (requested provided : UInt64),
      Runs false env m 9 store
        ([requested, provided].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ provided ≤ 1)
      (TimeRequest (requested = 1) (provided = 1)) r)) ∧
    (∀ (official ifr belowVfr belowTakeoff ceiling visibility : UInt64),
      Runs false env m 10 store
        ([official, ifr, belowVfr, belowTakeoff, ceiling, visibility].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (official ≤ 1 ∧ ifr ≤ 1 ∧ belowVfr ≤ 1 ∧ belowTakeoff ≤ 1 ∧ ceiling ≤ 1 ∧
              visibility ≤ 1)
      (OutWeather (official = 1) (ifr = 1) (belowVfr = 1) (belowTakeoff = 1) (ceiling = 1)
              (visibility = 1)) r)) ∧
    (∀ (usaf applicable advised : UInt64),
      Runs false env m 11 store
        ([usaf, applicable, advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (usaf ≤ 1 ∧ applicable ≤ 1 ∧ advised ≤ 1)
      (Density (usaf = 1) (applicable = 1) (advised = 1)) r)) ∧
    (∀ (specific concise understandable : UInt64),
      Runs false env m 12 store
        ([specific, concise, understandable].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (specific ≤ 1 ∧ concise ≤ 1 ∧ understandable ≤ 1)
      (TaxiRoute (specific = 1) (concise = 1) (understandable = 1)) r)) ∧
    (∀ (arrival temporary permanent available reported numberAndWord : UInt64),
      Runs false env m 13 store
        ([arrival, temporary, permanent, available, reported, numberAndWord].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (arrival ≤ 1 ∧ temporary ≤ 1 ∧ permanent ≤ 1 ∧ available ≤ 1 ∧ reported ≤ 1 ∧
              numberAndWord ≤ 1)
      (ShortNotice (arrival = 1) (temporary = 1) (permanent = 1) (available = 1) (reported = 1)
              (numberAndWord = 1)) r)) ∧
    (∀ (applicable expected : UInt64),
      Runs false env m 14 store
        ([applicable, expected].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ expected ≤ 1)
      (GateTime (applicable = 1) (expected = 1)) r)) ∧
    (∀ (applicable engines ready : UInt64),
      Runs false env m 15 store
        ([applicable, engines, ready].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ engines ≤ 1 ∧ ready ≤ 1)
      (Startup (applicable = 1) (engines = 1) (ready = 1)) r)) ∧
    (∀ (applicable request room traffic approved : UInt64),
      Runs false env m 16 store
        ([applicable, request, room, traffic, approved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ request ≤ 1 ∧ room ≤ 1 ∧ traffic ≤ 1 ∧ approved ≤ 1)
      (DelayArea (applicable = 1) (request = 1) (room = 1) (traffic = 1) (approved = 1)) r)) ∧
    (∀ (applicable allNotified : UInt64),
      Runs false env m 17 store
        ([applicable, allNotified].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ allNotified ≤ 1)
      (Ended (applicable = 1) (allNotified = 1)) r)) ∧
    (∀ (sid published issued beacon : UInt64),
      Runs false env m 18 store
        ([sid, published, issued, beacon].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (sid ≤ 1 ∧ published ≤ 1 ∧ issued ≤ 1 ∧ beacon ≤ 1)
      (Frequency (sid = 1) (published = 1) (issued = 1) (beacon = 1)) r)) ∧
    (∀ (ifr militaryTurbine transportCargo change : UInt64),
      Runs false env m 19 store
        ([ifr, militaryTurbine, transportCargo, change].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (ifr ≤ 1 ∧ militaryTurbine ≤ 1 ∧ transportCargo ≤ 1 ∧ change ≤ 1)
      (MilChange (ifr = 1) (militaryTurbine = 1) (transportCargo = 1) (change = 1)) r)) ∧
    (∀ (canOverride departure emergency : UInt64),
      Runs false env m 20 store
        ([canOverride, departure, emergency].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (canOverride ≤ 1 ∧ departure ≤ 1 ∧ emergency ≤ 1)
      (Urgent (canOverride = 1) (departure = 1) (emergency = 1)) r)) ∧
    (∀ (usafTower ifr military transportCargo inFormation : UInt64),
      Runs false env m 21 store
        ([usafTower, ifr, military, transportCargo, inFormation].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (usafTower ≤ 1 ∧ ifr ≤ 1 ∧ military ≤ 1 ∧ transportCargo ≤ 1 ∧ inFormation ≤ 1)
      (Formation (usafTower = 1) (ifr = 1) (military = 1) (transportCargo = 1) (inFormation =
              1)) r)) ∧
    (∀ (civil militaryTransportCargo aboutHalf further directed : UInt64),
      Runs false env m 22 store
        ([civil, militaryTransportCargo, aboutHalf, further, directed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (civil ≤ 1 ∧ militaryTransportCargo ≤ 1 ∧ aboutHalf ≤ 1 ∧ further ≤ 1 ∧
              directed ≤ 1)
      (Contact (civil = 1) (militaryTransportCargo = 1) (aboutHalf = 1) (further = 1) (directed
              = 1)) r)) ∧
    (∀ (transportCargo height radioChange beaconChange : UInt64),
      Runs false env m 23 store
        ([transportCargo, height, radioChange, beaconChange].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (transportCargo ≤ 1 ∧ radioChange ≤ 1 ∧ beaconChange ≤ 1)
      (Radio (transportCargo = 1) height.toNat (radioChange = 1) (beaconChange = 1)) r)) ∧
    (∀ (runwayFirst cleared military wind : UInt64),
      Runs false env m 24 store
        ([runwayFirst, cleared, military, wind].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (runwayFirst ≤ 1 ∧ cleared ≤ 1 ∧ military ≤ 1 ∧ wind ≤ 1)
      (Clearance (runwayFirst = 1) (cleared = 1) (military = 1) (wind = 1)) r)) ∧
    (∀ (inRange differentFrequency departureAdvised arrivalAdvised : UInt64),
      Runs false env m 25 store
        ([inRange, differentFrequency, departureAdvised, arrivalAdvised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (inRange ≤ 1 ∧ differentFrequency ≤ 1 ∧ departureAdvised ≤ 1 ∧ arrivalAdvised ≤
              1)
      (FinalTraffic (inRange = 1) (differentFrequency = 1) (departureAdvised = 1)
              (arrivalAdvised = 1)) r)) ∧
    (∀ (leftCircle specific : UInt64),
      Runs false env m 26 store
        ([leftCircle, specific].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (leftCircle ≤ 1 ∧ specific ≤ 1)
      (Pattern (leftCircle = 1) (specific = 1)) r)) ∧
    (∀ (due supplied : UInt64),
      Runs false env m 27 store
        ([due, supplied].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (due ≤ 1 ∧ supplied ≤ 1)
      (ExtraInfo (due = 1) (supplied = 1)) r)) ∧
    (∀ (leg prominent recognizable : UInt64),
      Runs false env m 28 store
        ([leg, prominent, recognizable].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (leg ≤ 1 ∧ prominent ≤ 1 ∧ recognizable ≤ 1)
      (Fix (leg = 1) (prominent = 1) (recognizable = 1)) r)) ∧
    (∀ (ceilingLow visibilityLow ceiling visibility : UInt64),
      Runs false env m 29 store
        ([ceilingLow, visibilityLow, ceiling, visibility].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (ceilingLow ≤ 1 ∧ visibilityLow ≤ 1 ∧ ceiling ≤ 1 ∧ visibility ≤ 1)
      (InWeather (ceilingLow = 1) (visibilityLow = 1) (ceiling = 1) (visibility = 1)) r)) ∧
    (∀ (applicable agreement directive sent : UInt64),
      Runs false env m 30 store
        ([applicable, agreement, directive, sent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ agreement ≤ 1 ∧ directive ≤ 1 ∧ sent ≤ 1)
      (ForwardInfo (applicable = 1) (agreement = 1) (directive = 1) (sent = 1)) r)) ∧
    (∀ (ceiling visibility belowCircling differsAtis differsForwarded currentIssued : UInt64),
      Runs false env m 31 store
        ([ceiling, visibility, belowCircling, differsAtis, differsForwarded,
      currentIssued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (belowCircling ≤ 1 ∧ differsAtis ≤ 1 ∧ differsForwarded ≤ 1 ∧ currentIssued ≤
              1)
      (Changed ceiling.toNat visibility.toNat (belowCircling = 1) (differsAtis = 1)
              (differsForwarded = 1) (currentIssued = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro instrument station millibars askedNearest
    exact (source_call env store instrument station millibars askedNearest).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, source instrument station millibars askedNearest, hv,
        source_exact instrument station millibars askedNearest⟩
  · intro military estimated labeled otherAirport identified
    exact (altimeter_call env store military estimated labeled otherAirport identified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, altimeter military estimated labeled otherAirport identified, hv,
        altimeter_exact military estimated labeled otherAirport identified⟩
  · intro specificRequest written scheduled givenSetting
    exact (outbound_call env store specificRequest written scheduled givenSetting).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, outbound specificRequest written scheduled givenSetting, hv,
        outbound_exact specificRequest written scheduled givenSetting⟩
  · intro tower sequenced vectors timely
    exact (inbound_call env store tower sequenced vectors timely).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inbound tower sequenced vectors timely, hv,
        inbound_exact tower sequenced vectors timely⟩
  · intro nonprecision rapid changes practical
    exact (falling_call env store nonprecision rapid changes practical).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, falling nonprecision rapid changes practical, hv,
        falling_exact nonprecision rapid changes practical⟩
  · intro otherSource instructed
    exact (obtain_call env store otherSource instructed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, obtain otherSource instructed, hv,
        obtain_exact otherSource instructed⟩
  · intro dial shear automated
    exact (windSource_call env store dial shear automated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, windSource dial shear automated, hv,
        windSource_exact dial shear automated⟩
  · intro requested provided
    exact (timeRequest_call env store requested provided).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, timeRequest requested provided, hv,
        timeRequest_exact requested provided⟩
  · intro official ifr belowVfr belowTakeoff ceiling visibility
    exact (outWeather_call env store official ifr belowVfr belowTakeoff ceiling visibility).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, outWeather official ifr belowVfr belowTakeoff ceiling visibility, hv,
        outWeather_exact official ifr belowVfr belowTakeoff ceiling visibility⟩
  · intro usaf applicable advised
    exact (density_call env store usaf applicable advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, density usaf applicable advised, hv,
        density_exact usaf applicable advised⟩
  · intro specific concise understandable
    exact (taxiRoute_call env store specific concise understandable).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, taxiRoute specific concise understandable, hv,
        taxiRoute_exact specific concise understandable⟩
  · intro arrival temporary permanent available reported numberAndWord
    exact (shortNotice_call env store arrival temporary permanent available reported numberAndWord).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, shortNotice arrival temporary permanent available reported numberAndWord, hv,
        shortNotice_exact arrival temporary permanent available reported numberAndWord⟩
  · intro applicable expected
    exact (gateTime_call env store applicable expected).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, gateTime applicable expected, hv,
        gateTime_exact applicable expected⟩
  · intro applicable engines ready
    exact (startup_call env store applicable engines ready).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, startup applicable engines ready, hv,
        startup_exact applicable engines ready⟩
  · intro applicable request room traffic approved
    exact (delayArea_call env store applicable request room traffic approved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, delayArea applicable request room traffic approved, hv,
        delayArea_exact applicable request room traffic approved⟩
  · intro applicable allNotified
    exact (ended_call env store applicable allNotified).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ended applicable allNotified, hv,
        ended_exact applicable allNotified⟩
  · intro sid published issued beacon
    exact (frequency_call env store sid published issued beacon).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, frequency sid published issued beacon, hv,
        frequency_exact sid published issued beacon⟩
  · intro ifr militaryTurbine transportCargo change
    exact (milChange_call env store ifr militaryTurbine transportCargo change).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, milChange ifr militaryTurbine transportCargo change, hv,
        milChange_exact ifr militaryTurbine transportCargo change⟩
  · intro canOverride departure emergency
    exact (urgent_call env store canOverride departure emergency).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, urgent canOverride departure emergency, hv,
        urgent_exact canOverride departure emergency⟩
  · intro usafTower ifr military transportCargo inFormation
    exact (formation_call env store usafTower ifr military transportCargo inFormation).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, formation usafTower ifr military transportCargo inFormation, hv,
        formation_exact usafTower ifr military transportCargo inFormation⟩
  · intro civil militaryTransportCargo aboutHalf further directed
    exact (contact_call env store civil militaryTransportCargo aboutHalf further directed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, contact civil militaryTransportCargo aboutHalf further directed, hv,
        contact_exact civil militaryTransportCargo aboutHalf further directed⟩
  · intro transportCargo height radioChange beaconChange
    exact (radio_call env store transportCargo height radioChange beaconChange).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, radio transportCargo height radioChange beaconChange, hv,
        radio_exact transportCargo height radioChange beaconChange⟩
  · intro runwayFirst cleared military wind
    exact (clearance_call env store runwayFirst cleared military wind).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, clearance runwayFirst cleared military wind, hv,
        clearance_exact runwayFirst cleared military wind⟩
  · intro inRange differentFrequency departureAdvised arrivalAdvised
    exact (finalTraffic_call env store inRange differentFrequency departureAdvised arrivalAdvised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, finalTraffic inRange differentFrequency departureAdvised arrivalAdvised, hv,
        finalTraffic_exact inRange differentFrequency departureAdvised arrivalAdvised⟩
  · intro leftCircle specific
    exact (pattern_call env store leftCircle specific).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pattern leftCircle specific, hv,
        pattern_exact leftCircle specific⟩
  · intro due supplied
    exact (extraInfo_call env store due supplied).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, extraInfo due supplied, hv,
        extraInfo_exact due supplied⟩
  · intro leg prominent recognizable
    exact (fix_call env store leg prominent recognizable).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, fix leg prominent recognizable, hv,
        fix_exact leg prominent recognizable⟩
  · intro ceilingLow visibilityLow ceiling visibility
    exact (inWeather_call env store ceilingLow visibilityLow ceiling visibility).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inWeather ceilingLow visibilityLow ceiling visibility, hv,
        inWeather_exact ceilingLow visibilityLow ceiling visibility⟩
  · intro applicable agreement directive sent
    exact (forwardInfo_call env store applicable agreement directive sent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, forwardInfo applicable agreement directive sent, hv,
        forwardInfo_exact applicable agreement directive sent⟩
  · intro ceiling visibility belowCircling differsAtis differsForwarded currentIssued
    exact (changed_call env store ceiling visibility belowCircling differsAtis differsForwarded currentIssued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      changed ceiling visibility belowCircling differsAtis differsForwarded currentIssued, hv,
        changed_exact ceiling visibility belowCircling differsAtis differsForwarded currentIssued⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Briefing
