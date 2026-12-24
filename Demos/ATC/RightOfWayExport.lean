module

public import Demos.ATC.RightOfWayVerified
public import Demos.ATC.RightOfWayProof
public import Verified.Call

@[expose] public section

/-! The exports of `atcRightOfWay.wasm`, functions 10 to 34 in the order of
`Demos/ATC/RightOfWay.lean`.  Every call keeps the store and returns one word, the word function's
result on every input (the theorems `X_call`), and `Behavior` states that word's meaning in the
specification's terms from the exactness theorems of `Demos/ATC/RightOfWayProof.lean`: 0 exactly
for a malformed word, and otherwise the test's, the table's, or the classification's code of the
specification's predicate.  The theorems carry no premise on the host, whose obligation is to
supply the facts that `Demos/ATC/RightOfWaySpec.lean` lists. -/

namespace Demos.ATC.RightOfWay

open Wasm LeanExe.Pipeline

def vals (ws : List UInt64) : List Value := ws.map Value.i64

/-- Every run of function `idx` on the words `ws` returns the words `outs` and keeps the store. -/
def Returns (mod : Wasm.Module) (idx : Nat) (env : HostEnv Unit) (store : Store Unit)
    (ws outs : List UInt64) : Prop :=
  Runs false env mod idx store (vals ws).reverse fun final vs =>
    final = store ∧ vs = (vals outs).reverse

/-- Every run of function `idx` on the words `ws` keeps the store and returns one word, which
meets `Q`. -/
def Answers (mod : Wasm.Module) (idx : Nat) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (Q : UInt64 → Prop) : Prop :=
  ∃ out, Returns mod idx env store ws [out] ∧ Q out

theorem vigilance_call (env : HostEnv Unit) (store : Store Unit) (weather vigilant : UInt64) :
    Returns compiled.module 10 env store [weather, vigilant] [vigilance weather vigilant] := by
  have h := compiled.vigilance.pure env store (weather, vigilant)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem giveWay_call (env : HostEnv Unit) (store : Store Unit) (priority gaveWay above under ahead
    wellClear : UInt64) :
    Returns compiled.module 11 env store [priority, gaveWay, above, under, ahead, wellClear]
      [giveWay priority gaveWay above under ahead wellClear] := by
  have h := compiled.giveWay.pure env store (priority, gaveWay, above, under, ahead, wellClear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem distress_call (env : HostEnv Unit) (store : Store Unit) (own other : UInt64) :
    Returns compiled.module 12 env store [own, other] [distress own other] := by
  have h := compiled.distress.pure env store (own, other)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem rightHand_call (env : HostEnv Unit) (store : Store Unit) (same converging level headon
    ownRight otherRight : UInt64) :
    Returns compiled.module 13 env store [same, converging, level, headon, ownRight, otherRight]
      [rightHand same converging level headon ownRight otherRight] := by
  have h := compiled.rightHand.pure env store (same, converging, level, headon, ownRight,
    otherRight)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem categories_call (env : HostEnv Unit) (store : Store Unit) (same converging level headon own
    other ownTows otherTows : UInt64) :
    Returns compiled.module 14 env store [same, converging, level, headon, own, other, ownTows,
      otherTows] [categories same converging level headon own other ownTows otherTows] := by
  have h := compiled.categories.pure env store (same, converging, level, headon, own, other,
    ownTows, otherTows)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem headOn_call (env : HostEnv Unit) (store : Store Unit) (headon turn : UInt64) :
    Returns compiled.module 15 env store [headon, turn] [headOn headon turn] := by
  have h := compiled.headOn.pure env store (headon, turn)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem overtaken_call (env : HostEnv Unit) (store : Store Unit) (ownOvertaking otherOvertaking :
    UInt64) :
    Returns compiled.module 16 env store [ownOvertaking, otherOvertaking] [overtaken ownOvertaking
      otherOvertaking] := by
  have h := compiled.overtaken.pure env store (ownOvertaking, otherOvertaking)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem overtaking_call (env : HostEnv Unit) (store : Store Unit) (overtakes turn wellClear :
    UInt64) :
    Returns compiled.module 17 env store [overtakes, turn, wellClear] [overtaking overtakes turn
      wellClear] := by
  have h := compiled.overtaking.pure env store (overtakes, turn, wellClear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem landing_call (env : HostEnv Unit) (store : Store Unit) (ownFinal otherFinal : UInt64) :
    Returns compiled.module 18 env store [ownFinal, otherFinal] [landing ownFinal otherFinal] := by
  have h := compiled.landing.pure env store (ownFinal, otherFinal)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem forcing_call (env : HostEnv Unit) (store : Store Unit) (claims landed makingWay forced :
    UInt64) :
    Returns compiled.module 19 env store [claims, landed, makingWay, forced] [forcing claims landed
      makingWay forced] := by
  have h := compiled.forcing.pure env store (claims, landed, makingWay, forced)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem lower_call (env : HostEnv Unit) (store : Store Unit) (ownApproach otherApproach ownAltitude
    otherAltitude : UInt64) :
    Returns compiled.module 20 env store [ownApproach, otherApproach, ownAltitude, otherAltitude]
      [lower ownApproach otherApproach ownAltitude otherAltitude] := by
  have h := compiled.lower.pure env store (ownApproach, otherApproach, ownAltitude, otherAltitude)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem cutIn_call (env : HostEnv Unit) (store : Store Unit) (ownApproach otherApproach ownAltitude
    otherAltitude otherFinal cut overtook : UInt64) :
    Returns compiled.module 21 env store [ownApproach, otherApproach, ownAltitude, otherAltitude,
      otherFinal, cut, overtook] [cutIn ownApproach otherApproach ownAltitude otherAltitude
      otherFinal cut overtook] := by
  have h := compiled.cutIn.pure env store (ownApproach, otherApproach, ownAltitude, otherAltitude,
    otherFinal, cut, overtook)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem waterVessels_call (env : HostEnv Unit) (store : Store Unit) (vessel clear unimpeded :
    UInt64) :
    Returns compiled.module 22 env store [vessel, clear, unimpeded] [waterVessels vessel clear
      unimpeded] := by
  have h := compiled.waterVessels.pure env store (vessel, clear, unimpeded)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem waterGiveWay_call (env : HostEnv Unit) (store : Store Unit) (priority gaveWay : UInt64) :
    Returns compiled.module 23 env store [priority, gaveWay] [waterGiveWay priority gaveWay] := by
  have h := compiled.waterGiveWay.pure env store (priority, gaveWay)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem crossing_call (env : HostEnv Unit) (store : Store Unit) (crosses ownRight otherRight :
    UInt64) :
    Returns compiled.module 24 env store [crosses, ownRight, otherRight] [crossing crosses ownRight
      otherRight] := by
  have h := compiled.crossing.pure env store (crosses, ownRight, otherRight)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem waterHeadOn_call (env : HostEnv Unit) (store : Store Unit) (headon turn wellClear : UInt64)
    :
    Returns compiled.module 25 env store [headon, turn, wellClear] [waterHeadOn headon turn
      wellClear] := by
  have h := compiled.waterHeadOn.pure env store (headon, turn, wellClear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem waterOvertaken_call (env : HostEnv Unit) (store : Store Unit) (ownOvertaking otherOvertaking
    : UInt64) :
    Returns compiled.module 26 env store [ownOvertaking, otherOvertaking] [waterOvertaken
      ownOvertaking otherOvertaking] := by
  have h := compiled.waterOvertaken.pure env store (ownOvertaking, otherOvertaking)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem waterOvertaking_call (env : HostEnv Unit) (store : Store Unit) (overtakes turn wellClear :
    UInt64) :
    Returns compiled.module 27 env store [overtakes, turn, wellClear] [waterOvertaking overtakes
      turn wellClear] := by
  have h := compiled.waterOvertaking.pure env store (overtakes, turn, wellClear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem care_call (env : HostEnv Unit) (store : Store Unit) (risk careful limitations : UInt64) :
    Returns compiled.module 28 env store [risk, careful, limitations] [care risk careful
      limitations] := by
  have h := compiled.care.pure env store (risk, careful, limitations)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem night_call (env : HostEnv Unit) (store : Store Unit) (sunset unseen sunLow alaska : UInt64)
    :
    Returns compiled.module 29 env store [sunset, unseen, sunLow, alaska] [night sunset unseen
      sunLow alaska] := by
  have h := compiled.night.pure env store (sunset, unseen, sunLow, alaska)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem positionLights_call (env : HostEnv Unit) (store : Store Unit) (period operating lit :
    UInt64) :
    Returns compiled.module 30 env store [period, operating, lit] [positionLights period operating
      lit] := by
  have h := compiled.positionLights.pure env store (period, operating, lit)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem parking_call (env : HostEnv Unit) (store : Store Unit) (period parks near illuminated lit
    marked : UInt64) :
    Returns compiled.module 31 env store [period, parks, near, illuminated, lit, marked] [parking
      period parks near illuminated lit marked] := by
  have h := compiled.parking.pure env store (period, parks, near, illuminated, lit, marked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem anchoring_call (env : HostEnv Unit) (store : Store Unit) (period anchored lit exempt :
    UInt64) :
    Returns compiled.module 32 env store [period, anchored, lit, exempt] [anchoring period anchored
      lit exempt] := by
  have h := compiled.anchoring.pure env store (period, anchored, lit, exempt)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem anticollision_call (env : HostEnv Unit) (store : Store Unit) (equipped operating lit off :
    UInt64) :
    Returns compiled.module 33 env store [equipped, operating, lit, off] [anticollision equipped
      operating lit off] := by
  have h := compiled.anticollision.pure env store (equipped, operating, lit, off)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem groundCritical_call (env : HostEnv Unit) (store : Store Unit) (taxi vertical hover airTaxi
    takeoff landing : UInt64) :
    Returns compiled.module 34 env store [taxi, vertical, hover, airTaxi, takeoff, landing]
      [groundCritical taxi vertical hover airTaxi takeoff landing] := by
  have h := compiled.groundCritical.pure env store (taxi, vertical, hover, airTaxi, takeoff,
    landing)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every export on every input: the word that it returns has the meaning that the exactness
theorems give it. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ weather vigilant : UInt64, Answers mod 10 env store [weather, vigilant] fun out => Decides
        out (Bit weather ∧ Bit vigilant) (Vigilance (weather = 1) (vigilant = 1))) ∧
    (∀ priority gaveWay above under ahead wellClear : UInt64, Answers mod 11 env store [priority,
        gaveWay, above, under, ahead, wellClear] fun out => Decides out (Bit priority ∧ Bit gaveWay
        ∧ Bit above ∧ Bit under ∧ Bit ahead ∧ Bit wellClear) (GiveWay (priority = 1) (gaveWay = 1)
        (above = 1) (under = 1) (ahead = 1) (wellClear = 1))) ∧
    (∀ own other : UInt64, Answers mod 12 env store [own, other] fun out => Ranks out (Bit own ∧ Bit
        other) (Distress (own = 1) (other = 1)) (Distress (other = 1) (own = 1))) ∧
    (∀ same converging level headon ownRight otherRight : UInt64, Answers mod 13 env store [same,
        converging, level, headon, ownRight, otherRight] fun out => Ranks out (Bit same ∧ Bit
        converging ∧ Bit level ∧ Bit headon ∧ Bit ownRight ∧ Bit otherRight) (RightHand (same = 1)
        (converging = 1) (level = 1) (headon = 1) (ownRight = 1) (otherRight = 1)) (RightHand (same
        = 1) (converging = 1) (level = 1) (headon = 1) (otherRight = 1) (ownRight = 1))) ∧
    (∀ same converging level headon own other ownTows otherTows : UInt64, Answers mod 14 env store
        [same, converging, level, headon, own, other, ownTows, otherTows] fun out => Ranks out (Bit
        same ∧ Bit converging ∧ Bit level ∧ Bit headon ∧ IsCraft own ∧ IsCraft other ∧ Bit ownTows ∧
        Bit otherTows) (∃ a b : Craft, a.code = own ∧ b.code = other ∧ Categories (same = 1)
        (converging = 1) (level = 1) (headon = 1) a b (ownTows = 1) (otherTows = 1)) (∃ a b : Craft,
        a.code = own ∧ b.code = other ∧ Categories (same = 1) (converging = 1) (level = 1) (headon =
        1) b a (otherTows = 1) (ownTows = 1))) ∧
    (∀ headon turn : UInt64, Answers mod 15 env store [headon, turn] fun out => Decides out (Bit
        headon ∧ IsTurn turn) (∃ t : Turn, t.code = turn ∧ HeadOn (headon = 1) t)) ∧
    (∀ ownOvertaking otherOvertaking : UInt64, Answers mod 16 env store [ownOvertaking,
        otherOvertaking] fun out => Ranks out (Bit ownOvertaking ∧ Bit otherOvertaking) (Overtaken
        (ownOvertaking = 1) (otherOvertaking = 1)) (Overtaken (otherOvertaking = 1) (ownOvertaking =
        1))) ∧
    (∀ overtakes turn wellClear : UInt64, Answers mod 17 env store [overtakes, turn, wellClear] fun
        out => Decides out (Bit overtakes ∧ IsTurn turn ∧ Bit wellClear) (∃ t : Turn, t.code = turn
        ∧ Overtaking (overtakes = 1) t (wellClear = 1))) ∧
    (∀ ownFinal otherFinal : UInt64, Answers mod 18 env store [ownFinal, otherFinal] fun out =>
        Ranks out (Bit ownFinal ∧ Bit otherFinal) (Landing (ownFinal = 1) (otherFinal = 1)) (Landing
        (otherFinal = 1) (ownFinal = 1))) ∧
    (∀ claims landed makingWay forced : UInt64, Answers mod 19 env store [claims, landed, makingWay,
        forced] fun out => Decides out (Bit claims ∧ Bit landed ∧ Bit makingWay ∧ Bit forced)
        (Forcing (claims = 1) (landed = 1) (makingWay = 1) (forced = 1))) ∧
    (∀ ownApproach otherApproach ownAltitude otherAltitude : UInt64, Answers mod 20 env store
        [ownApproach, otherApproach, ownAltitude, otherAltitude] fun out => Ranks out (Bit
        ownApproach ∧ Bit otherApproach) (Lower (ownApproach = 1) (otherApproach = 1)
        ownAltitude.toNat otherAltitude.toNat) (Lower (otherApproach = 1) (ownApproach = 1)
        otherAltitude.toNat ownAltitude.toNat)) ∧
    (∀ ownApproach otherApproach ownAltitude otherAltitude otherFinal cut overtook : UInt64, Answers
        mod 21 env store [ownApproach, otherApproach, ownAltitude, otherAltitude, otherFinal, cut,
        overtook] fun out => Decides out (Bit ownApproach ∧ Bit otherApproach ∧ Bit otherFinal ∧ Bit
        cut ∧ Bit overtook) (CutIn (ownApproach = 1) (otherApproach = 1) ownAltitude.toNat
        otherAltitude.toNat (otherFinal = 1) (cut = 1) (overtook = 1))) ∧
    (∀ vessel clear unimpeded : UInt64, Answers mod 22 env store [vessel, clear, unimpeded] fun out
        => Decides out (Bit vessel ∧ Bit clear ∧ Bit unimpeded) (WaterVessels (vessel = 1) (clear =
        1) (unimpeded = 1))) ∧
    (∀ priority gaveWay : UInt64, Answers mod 23 env store [priority, gaveWay] fun out => Decides
        out (Bit priority ∧ Bit gaveWay) (WaterGiveWay (priority = 1) (gaveWay = 1))) ∧
    (∀ crosses ownRight otherRight : UInt64, Answers mod 24 env store [crosses, ownRight,
        otherRight] fun out => Ranks out (Bit crosses ∧ Bit ownRight ∧ Bit otherRight) (Crossing
        (crosses = 1) (ownRight = 1) (otherRight = 1)) (Crossing (crosses = 1) (otherRight = 1)
        (ownRight = 1))) ∧
    (∀ headon turn wellClear : UInt64, Answers mod 25 env store [headon, turn, wellClear] fun out =>
        Decides out (Bit headon ∧ IsTurn turn ∧ Bit wellClear) (∃ t : Turn, t.code = turn ∧
        WaterHeadOn (headon = 1) t (wellClear = 1))) ∧
    (∀ ownOvertaking otherOvertaking : UInt64, Answers mod 26 env store [ownOvertaking,
        otherOvertaking] fun out => Ranks out (Bit ownOvertaking ∧ Bit otherOvertaking) (Overtaken
        (ownOvertaking = 1) (otherOvertaking = 1)) (Overtaken (otherOvertaking = 1) (ownOvertaking =
        1))) ∧
    (∀ overtakes turn wellClear : UInt64, Answers mod 27 env store [overtakes, turn, wellClear] fun
        out => Decides out (Bit overtakes ∧ IsTurn turn ∧ Bit wellClear) (∃ t : Turn, t.code = turn
        ∧ WaterOvertaking (overtakes = 1) t (wellClear = 1))) ∧
    (∀ risk careful limitations : UInt64, Answers mod 28 env store [risk, careful, limitations] fun
        out => Decides out (Bit risk ∧ Bit careful ∧ Bit limitations) (Care (risk = 1) (careful = 1)
        (limitations = 1))) ∧
    (∀ sunset unseen sunLow alaska : UInt64, Answers mod 29 env store [sunset, unseen, sunLow,
        alaska] fun out => Decides out (Bit sunset ∧ Bit unseen ∧ Bit sunLow ∧ Bit alaska) (Night
        (sunset = 1) (unseen = 1) (sunLow = 1) (alaska = 1))) ∧
    (∀ period operating lit : UInt64, Answers mod 30 env store [period, operating, lit] fun out =>
        Decides out (Bit period ∧ Bit operating ∧ Bit lit) (PositionLights (period = 1) (operating =
        1) (lit = 1))) ∧
    (∀ period parks near illuminated lit marked : UInt64, Answers mod 31 env store [period, parks,
        near, illuminated, lit, marked] fun out => Decides out (Bit period ∧ Bit parks ∧ Bit near ∧
        Bit illuminated ∧ Bit lit ∧ Bit marked) (Parking (period = 1) (parks = 1) (near = 1)
        (illuminated = 1) (lit = 1) (marked = 1))) ∧
    (∀ period anchored lit exempt : UInt64, Answers mod 32 env store [period, anchored, lit, exempt]
        fun out => Decides out (Bit period ∧ Bit anchored ∧ Bit lit ∧ Bit exempt) (Anchoring (period
        = 1) (anchored = 1) (lit = 1) (exempt = 1))) ∧
    (∀ equipped operating lit off : UInt64, Answers mod 33 env store [equipped, operating, lit, off]
        fun out => Decides out (Bit equipped ∧ Bit operating ∧ Bit lit ∧ Bit off) (Anticollision
        (equipped = 1) (operating = 1) (lit = 1) (off = 1))) ∧
    (∀ taxi vertical hover airTaxi takeoff landing : UInt64, Answers mod 34 env store [taxi,
        vertical, hover, airTaxi, takeoff, landing] fun out => Decides out (Bit taxi ∧ Bit vertical
        ∧ Bit hover ∧ Bit airTaxi ∧ Bit takeoff ∧ Bit landing) (GroundCritical (taxi = 1) (vertical
        = 1) (hover = 1) (airTaxi = 1) (takeoff = 1) (landing = 1)))

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun weather vigilant => ⟨_, vigilance_call env store weather vigilant, vigilance_decides weather
    vigilant⟩, fun priority gaveWay above under ahead wellClear => ⟨_, giveWay_call env store
    priority gaveWay above under ahead wellClear, giveWay_decides priority gaveWay above under ahead
    wellClear⟩, fun own other => ⟨_, distress_call env store own other, distress_ranks own other⟩,
    fun same converging level headon ownRight otherRight => ⟨_, rightHand_call env store same
    converging level headon ownRight otherRight, rightHand_ranks same converging level headon
    ownRight otherRight⟩, fun same converging level headon own other ownTows otherTows => ⟨_,
    categories_call env store same converging level headon own other ownTows otherTows,
    categories_ranks same converging level headon own other ownTows otherTows⟩, fun headon turn =>
    ⟨_, headOn_call env store headon turn, headOn_decides headon turn⟩, fun ownOvertaking
    otherOvertaking => ⟨_, overtaken_call env store ownOvertaking otherOvertaking, overtaken_ranks
    ownOvertaking otherOvertaking⟩, fun overtakes turn wellClear => ⟨_, overtaking_call env store
    overtakes turn wellClear, overtaking_decides overtakes turn wellClear⟩, fun ownFinal otherFinal
    => ⟨_, landing_call env store ownFinal otherFinal, landing_ranks ownFinal otherFinal⟩, fun
    claims landed makingWay forced => ⟨_, forcing_call env store claims landed makingWay forced,
    forcing_decides claims landed makingWay forced⟩, fun ownApproach otherApproach ownAltitude
    otherAltitude => ⟨_, lower_call env store ownApproach otherApproach ownAltitude otherAltitude,
    lower_ranks ownApproach otherApproach ownAltitude otherAltitude⟩, fun ownApproach otherApproach
    ownAltitude otherAltitude otherFinal cut overtook => ⟨_, cutIn_call env store ownApproach
    otherApproach ownAltitude otherAltitude otherFinal cut overtook, cutIn_decides ownApproach
    otherApproach ownAltitude otherAltitude otherFinal cut overtook⟩, fun vessel clear unimpeded =>
    ⟨_, waterVessels_call env store vessel clear unimpeded, waterVessels_decides vessel clear
    unimpeded⟩, fun priority gaveWay => ⟨_, waterGiveWay_call env store priority gaveWay,
    waterGiveWay_decides priority gaveWay⟩, fun crosses ownRight otherRight => ⟨_, crossing_call env
    store crosses ownRight otherRight, crossing_ranks crosses ownRight otherRight⟩, fun headon turn
    wellClear => ⟨_, waterHeadOn_call env store headon turn wellClear, waterHeadOn_decides headon
    turn wellClear⟩, fun ownOvertaking otherOvertaking => ⟨_, waterOvertaken_call env store
    ownOvertaking otherOvertaking, waterOvertaken_ranks ownOvertaking otherOvertaking⟩, fun
    overtakes turn wellClear => ⟨_, waterOvertaking_call env store overtakes turn wellClear,
    waterOvertaking_decides overtakes turn wellClear⟩, fun risk careful limitations => ⟨_, care_call
    env store risk careful limitations, care_decides risk careful limitations⟩, fun sunset unseen
    sunLow alaska => ⟨_, night_call env store sunset unseen sunLow alaska, night_decides sunset
    unseen sunLow alaska⟩, fun period operating lit => ⟨_, positionLights_call env store period
    operating lit, positionLights_decides period operating lit⟩, fun period parks near illuminated
    lit marked => ⟨_, parking_call env store period parks near illuminated lit marked,
    parking_decides period parks near illuminated lit marked⟩, fun period anchored lit exempt => ⟨_,
    anchoring_call env store period anchored lit exempt, anchoring_decides period anchored lit
    exempt⟩, fun equipped operating lit off => ⟨_, anticollision_call env store equipped operating
    lit off, anticollision_decides equipped operating lit off⟩, fun taxi vertical hover airTaxi
    takeoff landing => ⟨_, groundCritical_call env store taxi vertical hover airTaxi takeoff
    landing, groundCritical_decides taxi vertical hover airTaxi takeoff landing⟩⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "vigilance", 10), (0, "giveWay", 11), (0, "distress",
    12), (0, "rightHand", 13), (0, "categories", 14), (0, "headOn", 15), (0, "overtaken", 16), (0,
    "overtaking", 17), (0, "landing", 18), (0, "forcing", 19), (0, "lower", 20), (0, "cutIn", 21),
    (0, "waterVessels", 22), (0, "waterGiveWay", 23), (0, "crossing", 24), (0, "waterHeadOn", 25),
    (0, "waterOvertaken", 26), (0, "waterOvertaking", 27), (0, "care", 28), (0, "night", 29), (0,
    "positionLights", 30), (0, "parking", 31), (0, "anchoring", 32), (0, "anticollision", 33), (0,
    "groundCritical", 34), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

/-- Each export's name, function index, and number of words. -/
def signatures : List (String × Nat × Nat) :=
  [("vigilance", 10, 2), ("giveWay", 11, 6), ("distress", 12, 2), ("rightHand", 13, 6),
    ("categories", 14, 8), ("headOn", 15, 2), ("overtaken", 16, 2), ("overtaking", 17, 3),
    ("landing", 18, 2), ("forcing", 19, 4), ("lower", 20, 4), ("cutIn", 21, 7), ("waterVessels", 22,
    3), ("waterGiveWay", 23, 2), ("crossing", 24, 3), ("waterHeadOn", 25, 3), ("waterOvertaken", 26,
    2), ("waterOvertaking", 27, 3), ("care", 28, 3), ("night", 29, 4), ("positionLights", 30, 3),
    ("parking", 31, 6), ("anchoring", 32, 4), ("anticollision", 33, 4), ("groundCritical", 34, 6)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    (∀ s ∈ signatures, mod.findExport s.1 = some s.2.1 ∧
      (Wasm.Encoding.Spec.Validity.functionTypes mod)[s.2.1]? =
        some ⟨List.replicate s.2.2 .i64, [.i64]⟩) ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-- Runs of the compiled module on words of the cases: a glider over an airplane, an airplane
and a rotorcraft that no rule ranks, a pass ahead of a craft with the right-of-way that is not
well clear, and a malformed word in a position that the result does not read. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Returns compiled.module 14 env store [0, 1, 1, 0, 2, 4, 0, 0] [1] ∧
    Returns compiled.module 14 env store [0, 1, 1, 0, 4, 4, 0, 0] [3] ∧
    Returns compiled.module 11 env store [1, 1, 0, 0, 1, 0] [2] ∧
    Returns compiled.module 10 env store [0, 2] [0] := by
  have r1 := categories_call env store 0 1 1 0 2 4 0 0
  have r2 := categories_call env store 0 1 1 0 4 4 0 0
  have r3 := giveWay_call env store 1 1 0 0 1 0
  have r4 := vigilance_call env store 0 2
  exact ⟨r1, r2, r3, r4⟩

#print axioms vigilance_call
#print axioms giveWay_call
#print axioms distress_call
#print axioms rightHand_call
#print axioms categories_call
#print axioms headOn_call
#print axioms overtaken_call
#print axioms overtaking_call
#print axioms landing_call
#print axioms forcing_call
#print axioms lower_call
#print axioms cutIn_call
#print axioms waterVessels_call
#print axioms waterGiveWay_call
#print axioms crossing_call
#print axioms waterHeadOn_call
#print axioms waterOvertaken_call
#print axioms waterOvertaking_call
#print axioms care_call
#print axioms night_call
#print axioms positionLights_call
#print axioms parking_call
#print axioms anchoring_call
#print axioms anticollision_call
#print axioms groundCritical_call
#print axioms behavior
#print axioms interface
#print axioms nonvacuous_runs

end Demos.ATC.RightOfWay
