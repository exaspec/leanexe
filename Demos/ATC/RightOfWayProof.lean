module

public import Demos.ATC.RightOfWay

@[expose] public section

/-! The exactness of the word program of `Demos/ATC/RightOfWay.lean` against the predicates of
`Demos/ATC/RightOfWaySpec.lean`, on every input word.  For each test the word is 0 exactly when an
input word is malformed, 1 exactly when the words are valid and the provision holds, and 2 exactly
when they are valid and it fails (`Decides`).  For each priority table the word is 0 exactly for a
malformed word, and otherwise 1, 2, or 3 exactly when the own aircraft, the other craft, or neither
has the right-of-way under the rule (`Ranks`), which also shows that the rule never gives both the
right-of-way.  A Boolean word's truth is the proposition that it is 1, a class word's class and a
course word's change of course are those whose code it is, and an altitude word's altitude is its
value as a natural number. -/

namespace Demos.ATC.RightOfWay

theorem bit_iff (w : UInt64) : bit w = true ↔ Bit w := by
  unfold bit Bit
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have := UInt64.le_iff_toNat_le.mp h
    have one : (1 : UInt64).toNat = 1 := rfl
    rcases (by omega : w.toNat = 0 ∨ w.toNat = 1) with h0 | h0
    · exact .inl (UInt64.toNat_inj.mp (by rw [h0]; rfl))
    · exact .inr (UInt64.toNat_inj.mp (by rw [h0]; rfl))
  · rintro (rfl | rfl) <;> decide

theorem craft_iff (w : UInt64) : craft w = true ↔ IsCraft w := by
  unfold craft IsCraft
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h4⟩
    have := UInt64.le_iff_toNat_le.mp h1
    have := UInt64.le_iff_toNat_le.mp h4
    have one : (1 : UInt64).toNat = 1 := rfl
    have four : (4 : UInt64).toNat = 4 := rfl
    rcases (by omega : w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4) with
      h | h | h | h
    · exact ⟨.balloon, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
    · exact ⟨.glider, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
    · exact ⟨.airship, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
    · exact ⟨.otherPowered, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
  · rintro ⟨c, rfl⟩
    cases c <;> decide

theorem course_iff (w : UInt64) : course w = true ↔ IsTurn w := by
  unfold course IsTurn
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have := UInt64.le_iff_toNat_le.mp h
    have two : (2 : UInt64).toNat = 2 := rfl
    rcases (by omega : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2) with h | h | h
    · exact ⟨.none, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
    · exact ⟨.right, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
    · exact ⟨.left, UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
  · rintro ⟨t, rfl⟩
    cases t <;> decide

theorem turn_inj {x y : Turn} (h : x.code = y.code) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem exists_turn (t : Turn) (P : Turn → Prop) :
    (∃ x : Turn, x.code = t.code ∧ P x) ↔ P t :=
  ⟨fun ⟨_, hx, p⟩ => turn_inj hx ▸ p, fun p => ⟨t, rfl, p⟩⟩

theorem code_inj {x y : Craft} (h : x.code = y.code) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem exists_codes (a b : Craft) (P : Craft → Craft → Prop) :
    (∃ x y : Craft, x.code = a.code ∧ y.code = b.code ∧ P x y) ↔ P a b :=
  ⟨fun ⟨_, _, hx, hy, p⟩ => code_inj hx ▸ code_inj hy ▸ p, fun p => ⟨a, b, rfl, rfl, p⟩⟩

theorem test_decides {ok holds : Bool} {valid P : Prop} (hv : ok = true ↔ valid)
    (hp : valid → (holds = true ↔ P)) : Decides (test ok holds) valid P := by
  unfold Decides test
  cases ok with
  | false =>
    have : ¬ valid := fun h => by simpa using hv.mpr h
    simp [this]
  | true =>
    have v := hv.mp rfl
    have e := hp v
    cases holds <;> simp_all

theorem table_ranks {ok own other : Bool} {valid O T : Prop} (hv : ok = true ↔ valid)
    (ho : valid → (own = true ↔ O)) (ht : valid → (other = true ↔ T))
    (hx : valid → ¬ (O ∧ T)) : Ranks (table ok own other) valid O T := by
  unfold Ranks table
  cases ok with
  | false =>
    have : ¬ valid := fun h => by simpa using hv.mpr h
    simp [this]
  | true =>
    have v := hv.mp rfl
    have eo := ho v
    have et := ht v
    have x := hx v
    cases own <;> cases other <;> simp_all

/-! §91.113. -/

theorem vigilance_decides (weather vigilant : UInt64) :
    Decides (vigilance weather vigilant) (Bit weather ∧ Bit vigilant)
      (Vigilance (weather = 1) (vigilant = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem giveWay_decides (priority gaveWay above under ahead wellClear : UInt64) :
    Decides (giveWay priority gaveWay above under ahead wellClear)
      (Bit priority ∧ Bit gaveWay ∧ Bit above ∧ Bit under ∧ Bit ahead ∧ Bit wellClear)
      (GiveWay (priority = 1) (gaveWay = 1) (above = 1) (under = 1) (ahead = 1)
        (wellClear = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem distress_ranks (own other : UInt64) :
    Ranks (distress own other) (Bit own ∧ Bit other) (Distress (own = 1) (other = 1))
      (Distress (other = 1) (own = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem rightHand_ranks (same converging level headon ownRight otherRight : UInt64) :
    Ranks (rightHand same converging level headon ownRight otherRight)
      (Bit same ∧ Bit converging ∧ Bit level ∧ Bit headon ∧ Bit ownRight ∧
        Bit otherRight)
      (RightHand (same = 1) (converging = 1) (level = 1) (headon = 1) (ownRight = 1)
        (otherRight = 1))
      (RightHand (same = 1) (converging = 1) (level = 1) (headon = 1) (otherRight = 1)
        (ownRight = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem outranks_code (a b : Craft) (aTows bTows : Bool) :
    outranks a.code b.code aTows bTows = true ↔
      CategoryOver a b (aTows = true) (bTows = true) := by
  cases a <;> cases b <;> cases aTows <;> cases bTows <;> decide

theorem categoryOver_exclusive (a b : Craft) (aTows bTows : Bool) :
    ¬ (CategoryOver a b (aTows = true) (bTows = true) ∧
      CategoryOver b a (bTows = true) (aTows = true)) := by
  cases a <;> cases b <;> cases aTows <;> cases bTows <;> decide

theorem yes_iff (w : UInt64) : yes w = true ↔ w = 1 := beq_iff_eq

theorem categories_ranks
    (same converging level headon own other ownTows otherTows : UInt64) :
    Ranks (categories same converging level headon own other ownTows otherTows)
      (Bit same ∧ Bit converging ∧ Bit level ∧ Bit headon ∧ IsCraft own ∧
        IsCraft other ∧ Bit ownTows ∧ Bit otherTows)
      (∃ a b : Craft, a.code = own ∧ b.code = other ∧
        Categories (same = 1) (converging = 1) (level = 1) (headon = 1) a b
          (ownTows = 1) (otherTows = 1))
      (∃ a b : Craft, a.code = own ∧ b.code = other ∧
        Categories (same = 1) (converging = 1) (level = 1) (headon = 1) b a
          (otherTows = 1) (ownTows = 1)) := by
  have tows : ∀ w : UInt64, Bit w → (yes w = true ↔ w = 1) := fun w _ => yes_iff w
  refine table_ranks (by simp only [Bool.and_eq_true, bit_iff, craft_iff, and_assoc]) ?_ ?_ ?_
  · rintro ⟨s, c, l, h, ⟨a, rfl⟩, ⟨b, rfl⟩, t1, t2⟩
    refine Iff.trans ?_ (exists_codes a b _).symm
    have e := outranks_code a b (yes ownTows) (yes otherTows)
    rw [tows _ t1, tows _ t2] at e
    simp only [Bool.and_eq_true, e]
    rcases s with rfl | rfl <;> rcases c with rfl | rfl <;> rcases l with rfl | rfl <;>
      rcases h with rfl | rfl <;> simp [yes, Categories]
  · rintro ⟨s, c, l, h, ⟨a, rfl⟩, ⟨b, rfl⟩, t1, t2⟩
    refine Iff.trans ?_ (exists_codes a b (fun x y => Categories _ _ _ _ y x _ _)).symm
    have e := outranks_code b a (yes otherTows) (yes ownTows)
    rw [tows _ t1, tows _ t2] at e
    simp only [Bool.and_eq_true, e]
    rcases s with rfl | rfl <;> rcases c with rfl | rfl <;> rcases l with rfl | rfl <;>
      rcases h with rfl | rfl <;> simp [yes, Categories]
  · rintro ⟨-, -, -, -, -, -, t1, t2⟩
      ⟨⟨x, y, rfl, rfl, -, -, -, -, o⟩, ⟨x', y', hx, hy, -, -, -, -, t⟩⟩
    obtain rfl := (code_inj hx).symm
    obtain rfl := (code_inj hy).symm
    rcases t1 with rfl | rfl <;> rcases t2 with rfl | rfl
    · exact categoryOver_exclusive x y false false ⟨by simpa using o, by simpa using t⟩
    · exact categoryOver_exclusive x y false true ⟨by simpa using o, by simpa using t⟩
    · exact categoryOver_exclusive x y true false ⟨by simpa using o, by simpa using t⟩
    · exact categoryOver_exclusive x y true true ⟨by simpa using o, by simpa using t⟩

theorem headOn_decides (headon turn : UInt64) :
    Decides (headOn headon turn) (Bit headon ∧ IsTurn turn)
      (∃ t : Turn, t.code = turn ∧ HeadOn (headon = 1) t) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, course_iff])
    (by
      rintro ⟨a, ⟨t, rfl⟩⟩
      refine Iff.trans ?_ (exists_turn t _).symm
      rcases a with rfl | rfl <;> cases t <;> decide)

theorem overtaken_ranks (ownOvertaking otherOvertaking : UInt64) :
    Ranks (overtaken ownOvertaking otherOvertaking) (Bit ownOvertaking ∧ Bit otherOvertaking)
      (Overtaken (ownOvertaking = 1) (otherOvertaking = 1))
      (Overtaken (otherOvertaking = 1) (ownOvertaking = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem overtaking_decides (overtakes turn wellClear : UInt64) :
    Decides (overtaking overtakes turn wellClear) (Bit overtakes ∧ IsTurn turn ∧ Bit wellClear)
      (∃ t : Turn, t.code = turn ∧ Overtaking (overtakes = 1) t (wellClear = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, course_iff, and_assoc])
    (by
      rintro ⟨a, ⟨t, rfl⟩, c⟩
      refine Iff.trans ?_ (exists_turn t _).symm
      rcases a with rfl | rfl <;> rcases c with rfl | rfl <;> cases t <;> decide)

theorem landing_ranks (ownFinal otherFinal : UInt64) :
    Ranks (landing ownFinal otherFinal) (Bit ownFinal ∧ Bit otherFinal)
      (Landing (ownFinal = 1) (otherFinal = 1)) (Landing (otherFinal = 1) (ownFinal = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem forcing_decides (claims landed makingWay forced : UInt64) :
    Decides (forcing claims landed makingWay forced)
      (Bit claims ∧ Bit landed ∧ Bit makingWay ∧ Bit forced)
      (Forcing (claims = 1) (landed = 1) (makingWay = 1) (forced = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem lower_ranks (ownApproach otherApproach ownAltitude otherAltitude : UInt64) :
    Ranks (lower ownApproach otherApproach ownAltitude otherAltitude)
      (Bit ownApproach ∧ Bit otherApproach)
      (Lower (ownApproach = 1) (otherApproach = 1) ownAltitude.toNat otherAltitude.toNat)
      (Lower (otherApproach = 1) (ownApproach = 1) otherAltitude.toNat ownAltitude.toNat) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [yes, UInt64.lt_iff_toNat_lt])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [yes, UInt64.lt_iff_toNat_lt])
    (fun _ ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ => by omega)

theorem cutIn_decides
    (ownApproach otherApproach ownAltitude otherAltitude otherFinal cut overtook : UInt64) :
    Decides (cutIn ownApproach otherApproach ownAltitude otherAltitude otherFinal cut overtook)
      (Bit ownApproach ∧ Bit otherApproach ∧ Bit otherFinal ∧ Bit cut ∧ Bit overtook)
      (CutIn (ownApproach = 1) (otherApproach = 1) ownAltitude.toNat otherAltitude.toNat
        (otherFinal = 1) (cut = 1) (overtook = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by
      rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
        simp [yes, UInt64.lt_iff_toNat_lt])

/-! §91.115. -/

theorem waterVessels_decides (vessel clear unimpeded : UInt64) :
    Decides (waterVessels vessel clear unimpeded) (Bit vessel ∧ Bit clear ∧ Bit unimpeded)
      (WaterVessels (vessel = 1) (clear = 1) (unimpeded = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem waterGiveWay_decides (priority gaveWay : UInt64) :
    Decides (waterGiveWay priority gaveWay) (Bit priority ∧ Bit gaveWay)
      (WaterGiveWay (priority = 1) (gaveWay = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem crossing_ranks (crosses ownRight otherRight : UInt64) :
    Ranks (crossing crosses ownRight otherRight) (Bit crosses ∧ Bit ownRight ∧ Bit otherRight)
      (Crossing (crosses = 1) (ownRight = 1) (otherRight = 1))
      (Crossing (crosses = 1) (otherRight = 1) (ownRight = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem waterHeadOn_decides (headon turn wellClear : UInt64) :
    Decides (waterHeadOn headon turn wellClear)
      (Bit headon ∧ IsTurn turn ∧ Bit wellClear)
      (∃ t : Turn, t.code = turn ∧ WaterHeadOn (headon = 1) t (wellClear = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, course_iff, and_assoc])
    (by
      rintro ⟨a, ⟨t, rfl⟩, c⟩
      refine Iff.trans ?_ (exists_turn t _).symm
      rcases a with rfl | rfl <;> rcases c with rfl | rfl <;> cases t <;> decide)

theorem waterOvertaken_ranks (ownOvertaking otherOvertaking : UInt64) :
    Ranks (waterOvertaken ownOvertaking otherOvertaking)
      (Bit ownOvertaking ∧ Bit otherOvertaking)
      (Overtaken (ownOvertaking = 1) (otherOvertaking = 1))
      (Overtaken (otherOvertaking = 1) (ownOvertaking = 1)) :=
  table_ranks (by simp only [Bool.and_eq_true, bit_iff])
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)
    (by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

theorem waterOvertaking_decides (overtakes turn wellClear : UInt64) :
    Decides (waterOvertaking overtakes turn wellClear)
      (Bit overtakes ∧ IsTurn turn ∧ Bit wellClear)
      (∃ t : Turn, t.code = turn ∧ WaterOvertaking (overtakes = 1) t (wellClear = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, course_iff, and_assoc])
    (by
      rintro ⟨a, ⟨t, rfl⟩, c⟩
      refine Iff.trans ?_ (exists_turn t _).symm
      rcases a with rfl | rfl <;> rcases c with rfl | rfl <;> cases t <;> decide)

theorem care_decides (risk careful limitations : UInt64) :
    Decides (care risk careful limitations) (Bit risk ∧ Bit careful ∧ Bit limitations)
      (Care (risk = 1) (careful = 1) (limitations = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

/-! §91.209. -/

theorem night_decides (sunset unseen sunLow alaska : UInt64) :
    Decides (night sunset unseen sunLow alaska)
      (Bit sunset ∧ Bit unseen ∧ Bit sunLow ∧ Bit alaska)
      (Night (sunset = 1) (unseen = 1) (sunLow = 1) (alaska = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem positionLights_decides (period operating lit : UInt64) :
    Decides (positionLights period operating lit) (Bit period ∧ Bit operating ∧ Bit lit)
      (PositionLights (period = 1) (operating = 1) (lit = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem parking_decides (period parks near illuminated lit marked : UInt64) :
    Decides (parking period parks near illuminated lit marked)
      (Bit period ∧ Bit parks ∧ Bit near ∧ Bit illuminated ∧ Bit lit ∧ Bit marked)
      (Parking (period = 1) (parks = 1) (near = 1) (illuminated = 1) (lit = 1) (marked = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem anchoring_decides (period anchored lit exempt : UInt64) :
    Decides (anchoring period anchored lit exempt)
      (Bit period ∧ Bit anchored ∧ Bit lit ∧ Bit exempt)
      (Anchoring (period = 1) (anchored = 1) (lit = 1) (exempt = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

theorem anticollision_decides (equipped operating lit off : UInt64) :
    Decides (anticollision equipped operating lit off)
      (Bit equipped ∧ Bit operating ∧ Bit lit ∧ Bit off)
      (Anticollision (equipped = 1) (operating = 1) (lit = 1) (off = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

/-! §135.100(c) and (d). -/

theorem groundCritical_decides (taxi vertical hover airTaxi takeoff landing : UInt64) :
    Decides (groundCritical taxi vertical hover airTaxi takeoff landing)
      (Bit taxi ∧ Bit vertical ∧ Bit hover ∧ Bit airTaxi ∧ Bit takeoff ∧ Bit landing)
      (GroundCritical (taxi = 1) (vertical = 1) (hover = 1) (airTaxi = 1) (takeoff = 1)
        (landing = 1)) :=
  test_decides (by simp only [Bool.and_eq_true, bit_iff, and_assoc])
    (by rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide)

end Demos.ATC.RightOfWay
