module

public import Demos.ATC.SpecialProof
public import Demos.ATC.BoundedReadings

@[expose] public section

namespace Demos.ATC.Special.Bounds

def bit (b : Bool) : UInt64 := if b then 1 else 0

private theorem bit_bound (b : Bool) : bit b ≤ 1 := by cases b <;> decide
private theorem bit_one (b : Bool) : bit b = 1 ↔ b := by cases b <;> decide

def PairValid (lead following : UInt64) : Prop :=
  1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3

def Minimum (feet : Nat) (distance : Rat) : Prop := (feet : Rat) ≤ distance

def Pads (markings instructed : Bool) (d : Rat) (conflict : Bool) : Prop :=
  (markings ∨ instructed) ∧ Minimum 200 d ∧ ¬conflict

def DepartureAhead (lead following : Nat) (airborne beyond turned : Bool)
    (d : Rat) (landmarks : Bool) : Prop :=
  airborne ∧ (beyond ∨ turned ∨ landmarks ∧
    (lead = 1 ∧ following = 1 ∧ Minimum 1500 d ∨
     lead ≤ 2 ∧ following ≤ 2 ∧ Minimum 3000 d ∨ Minimum 6000 d))

def ArrivalAhead (lead following : Nat) (landing landed clear day : Bool)
    (d : Rat) (landmarks : Bool) : Prop :=
  landed ∧ (clear ∨ landing ∧ day ∧ landmarks ∧ (lead = 1 ∨ lead = 2) ∧
    (following = 1 ∧ Minimum 2000 d ∨ following = 2 ∧ Minimum 2500 d))

private theorem answer {v p : Prop} {word : UInt64}
    (a : Assessment.Reply v p word) (ok : v) :
    (word = 1 ↔ p) ∧ (word = 2 ↔ ¬p) := by
  simpa only [ok, true_and] using a.2

theorem pads_whole (markings instructed : Bool) (d : UInt64) (conflict : Bool) :
    let v := simultaneous d (bit conflict) (bit markings) (bit instructed)
    let p := Pads markings instructed (d.toNat : Rat) conflict
    (v = 1 ↔ p) ∧ (v = 2 ↔ ¬p) := by
  simpa only [bit_one, Minimum, Pads, Simultaneous, Rat.natCast_le_natCast]
    using answer (simultaneous_exact d (bit conflict) (bit markings) (bit instructed))
      ⟨bit_bound _, bit_bound _, bit_bound _⟩

theorem departure_whole {l f : UInt64} (valid : PairValid l f)
    (airborne beyond turned : Bool) (d : UInt64) (marks : Bool) :
    let v := waterDeparture l f d (bit airborne) (bit beyond) (bit turned) (bit marks)
    let p := DepartureAhead l.toNat f.toNat airborne beyond turned (d.toNat : Rat) marks
    (v = 1 ↔ p) ∧ (v = 2 ↔ ¬p) := by
  obtain ⟨a, b, c, e⟩ := valid
  simpa only [bit_one, Minimum, DepartureAhead, WaterDeparture, Rat.natCast_le_natCast]
    using answer (waterDeparture_exact l f d (bit airborne) (bit beyond) (bit turned) (bit marks))
      ⟨a, b, c, e, bit_bound _, bit_bound _, bit_bound _, bit_bound _⟩

theorem arrival_whole {l f : UInt64} (valid : PairValid l f)
    (landing landed clear day : Bool) (d : UInt64) (marks : Bool) :
    let v := waterArrival l f d (bit landing) (bit landed) (bit clear) (bit day) (bit marks)
    let p := ArrivalAhead l.toNat f.toNat landing landed clear day (d.toNat : Rat) marks
    (v = 1 ↔ p) ∧ (v = 2 ↔ ¬p) := by
  obtain ⟨a, b, c, e⟩ := valid
  simpa only [bit_one, Minimum, ArrivalAhead, WaterArrival, Rat.natCast_le_natCast]
    using answer (waterArrival_exact l f d (bit landing) (bit landed) (bit clear) (bit day)
      (bit marks))
      ⟨a, b, c, e, bit_bound _, bit_bound _, bit_bound _, bit_bound _, bit_bound _⟩

private theorem increase {x y : Rat} (h : x ≤ y) {n : Nat} :
    Minimum n x → Minimum n y := fun hn => Rat.le_trans hn h

theorem pads_mono (markings instructed : Bool) {x y : Rat} (b : Bool) (h : x ≤ y) :
    Pads markings instructed x b → Pads markings instructed y b :=
  fun ⟨ok, d, clear⟩ => ⟨ok, increase h d, clear⟩

theorem departure_mono (l f : Nat) (airborne beyond turned : Bool)
    {x y : Rat} (b : Bool) (h : x ≤ y) :
    DepartureAhead l f airborne beyond turned x b →
      DepartureAhead l f airborne beyond turned y b := by
  rintro ⟨a, pastEnd | turn | ⟨marks, sep⟩⟩
  · exact ⟨a, .inl pastEnd⟩
  · exact ⟨a, .inr (.inl turn)⟩
  refine ⟨a, .inr (.inr ⟨marks, ?_⟩)⟩
  rcases sep with ⟨p, q, d⟩ | ⟨p, q, d⟩ | d
  · exact .inl ⟨p, q, increase h d⟩
  · exact .inr (.inl ⟨p, q, increase h d⟩)
  · exact .inr (.inr (increase h d))

theorem arrival_mono (l f : Nat) (landing landed clear day : Bool)
    {x y : Rat} (b : Bool) (h : x ≤ y) :
    ArrivalAhead l f landing landed clear day x b →
      ArrivalAhead l f landing landed clear day y b := by
  rintro ⟨a, c | ⟨land, light, marks, leader, sep⟩⟩
  · exact ⟨a, .inl c⟩
  refine ⟨a, .inr ⟨land, light, marks, leader, ?_⟩⟩
  rcases sep with ⟨f1, d⟩ | ⟨f2, d⟩
  · exact .inl ⟨f1, increase h d⟩
  · exact .inr ⟨f2, increase h d⟩

open Demos.ATC.BoundedReadings

theorem pads (lo hi : UInt64) (conflict : Option Bool) (markings instructed : Bool) :
    Reads lo hi conflict (Pads markings instructed)
      (evaluate lo hi conflict fun d c => simultaneous d (bit c) (bit markings) (bit instructed)) :=
  evaluate_exact
    (fun b _ _ p h => pads_mono markings instructed b h p) (pads_whole markings instructed) lo hi conflict

theorem departure {l f : UInt64} (valid : PairValid l f) (lo hi : UInt64)
    (marks : Option Bool) (airborne beyond turned : Bool) :
    Reads lo hi marks (DepartureAhead l.toNat f.toNat airborne beyond turned)
      (evaluate lo hi marks fun d b =>
        waterDeparture l f d (bit airborne) (bit beyond) (bit turned) (bit b)) :=
  evaluate_exact
    (fun b _ _ p h => departure_mono _ _ airborne beyond turned b h p)
    (departure_whole valid airborne beyond turned) lo hi marks

theorem arrival {l f : UInt64} (valid : PairValid l f) (lo hi : UInt64)
    (marks : Option Bool) (landing landed clear day : Bool) :
    Reads lo hi marks (ArrivalAhead l.toNat f.toNat landing landed clear day)
      (evaluate lo hi marks fun d b =>
        waterArrival l f d (bit landing) (bit landed) (bit clear) (bit day) (bit b)) :=
  evaluate_exact
    (fun b _ _ p h => arrival_mono _ _ landing landed clear day b h p)
    (arrival_whole valid landing landed clear day) lo hi marks

end Demos.ATC.Special.Bounds
