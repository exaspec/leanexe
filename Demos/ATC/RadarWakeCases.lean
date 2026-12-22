module

public import Demos.ATC.RadarWakeProof

@[expose] public section

/-! Cases of the radar wake checks, checked in the kernel and carried to the statements by the
theorems of `Demos/ATC/RadarWakeProof.lean`.  Distances are in milli-NM. -/

namespace Demos.ATC.RadarWake.Cases

open Demos.ATC.RadarWake
open Demos.ATC (WakeClass)

def categories : List WakeClass := [.A, .B, .C, .D, .E, .F, .G, .H, .I]

/-- Every cell of a table, row by row: leaders A to I, followers A to I, 0 for an empty cell. -/
def cells (t : Table) : List (List Nat) :=
  categories.map fun l => categories.map fun f => (tableCell t l f).toNat

/-- Table 5-5-1 as printed. -/
theorem table551_cells :
    cells .directlyBehind =
      [[0, 5000, 6000, 6000, 7000, 7000, 7000, 8000, 8000],
       [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 5000],
       [0, 0, 0, 0, 3500, 3500, 3500, 5000, 5000],
       [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 5000],
       [0, 0, 0, 0, 0, 0, 0, 0, 4000],
       [0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel

/-- Table 5-5-2 as printed: the cells (B, I), (C, I), (D, H), and (D, I) at 6 NM and (F, I) at
4 NM, every other cell as in Table 5-5-1. -/
theorem table552_cells :
    cells .onApproach =
      [[0, 5000, 6000, 6000, 7000, 7000, 7000, 8000, 8000],
       [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 6000],
       [0, 0, 0, 0, 3500, 3500, 3500, 5000, 6000],
       [0, 3000, 4000, 4000, 5000, 5000, 5000, 6000, 6000],
       [0, 0, 0, 0, 0, 0, 0, 0, 4000],
       [0, 0, 0, 0, 0, 0, 0, 0, 4000],
       [0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel

/-- The relation of each table at the cells that the two tables share and at a changed cell. -/
theorem relations :
    Table551 .C .E 3500 ∧ Table552 .C .E 3500 ∧ Table551 .B .I 5000 ∧ Table552 .B .I 6000 ∧
      Blank .directlyBehind .F .I ∧ Table552 .F .I 4000 ∧ Blank .onApproach .A .A := by
  refine ⟨by simp [Table551], by simp [Table552], by simp [Table551], by simp [Table552],
    (cell_blank _ _ _).mp (by decide), by simp [Table552], (cell_blank _ _ _).mp (by decide)⟩

/-! ## Distances at the boundary of 3.5 NM behind a category C leader -/

def behindC (current : Fact) (lo hi : UInt64) : Distance :=
  assessDistance .directlyBehind .C .E current lo hi

/-- The minimum itself meets; a lower bound one milli-NM below the minimum straddles; an upper
bound one milli-NM below it falls short; reversed bounds are inconsistent; a distance not current
is missing, and conflicting reports of its currency are inconsistent. -/
theorem boundary :
    behindC .yes 3500 3500 = .meets ∧ behindC .yes 3500 9000 = .meets ∧
      behindC .yes 3499 3500 = .straddle ∧ behindC .yes 3000 3499 = .short ∧
      behindC .yes 3501 3500 = .inconsistent ∧ behindC .no 4000 4000 = .missing ∧
      behindC .unknown 4000 4000 = .missing ∧ behindC .conflict 4000 4000 = .inconsistent := by
  decide +kernel

/-- The straddle of 3.5 NM by the bounds 3499 and 3500 has its witnesses at the bounds. -/
theorem straddle_example :
    Within 3499 3500 ((3500 : UInt64).toNat : Rat) ∧
      ((3500 : UInt64).toNat : Rat) ≤ ((3500 : UInt64).toNat : Rat) ∧
      Within 3499 3500 ((3499 : UInt64).toNat : Rat) ∧
      ((3499 : UInt64).toNat : Rat) < ((3500 : UInt64).toNat : Rat) :=
  straddle_witnesses (r := 3500) (by decide)

/-- An empty cell gives no requirement even for a short distance, and an empty cell is no proof
of separation: the same distance falls short of the cell of another pair. -/
theorem empty_cell :
    assessDistance .directlyBehind .F .I .yes 100 200 = .none ∧
      assessDistance .directlyBehind .E .I .yes 100 200 = .short ∧
      assessDistance .directlyBehind .A .A .unknown 0 0 = .none ∧
      assessDistance .directlyBehind .F .I .conflict 4 3 = .none := by
  decide +kernel

/-- The same distance meets Table 5-5-1 and falls short of Table 5-5-2 behind a category B
leader for a category I follower. -/
theorem tables_differ :
    assessDistance .directlyBehind .B .I .yes 5500 5500 = .meets ∧
      assessDistance .onApproach .B .I .yes 5500 5500 = .short := by
  decide +kernel

/-! ## NOWGT -/

theorem nowgt_cases :
    assessNowgt .yes .no .yes 10000 12000 = .meets ∧
      assessNowgt .no .yes .yes 9999 10000 = .straddle ∧
      assessNowgt .no .yes .yes 5000 9999 = .short ∧
      assessNowgt .no .no .yes 100 200 = .none ∧
      assessNowgt .unknown .no .yes 100 200 = .missing ∧
      assessNowgt .conflict .no .yes 100 200 = .inconsistent ∧
      assessNowgt .yes .unknown .no 20000 30000 = .missing := by
  decide +kernel

/-! ## The on-approach test -/

theorem approach_cases :
    assessApproach .yes .yes .unknown 0 .yes = .applies ∧
      assessApproach .yes .yes .unknown 0 .no = .notAtThreshold ∧
      assessApproach .yes .yes .unknown 0 .unknown = .unknown ∧
      assessApproach .yes .no .yes 2499 .yes = .applies ∧
      assessApproach .yes .no .yes 2500 .yes = .notApplicable ∧
      assessApproach .no .yes .no 0 .yes = .notApplicable ∧
      assessApproach .yes .unknown .no 0 .yes = .unknown ∧
      assessApproach .yes .yes .unknown 0 .conflict = .inconsistent ∧
      assessApproach .yes .yes .yes 3000 .yes = .inconsistent ∧
      assessApproach .no .conflict .no 0 .no = .inconsistent := by
  decide +kernel

/-! ## Radar substitution -/

theorem substitution_cases :
    assessSubstitution .f396 .A .B .yes .yes .yes .yes =
        ⟨.met, .met, .met, .met, .met, .met⟩ ∧
      (assessSubstitution .i396 .A .B .yes .yes .yes .yes).overall = .failed ∧
      (assessSubstitution .s397 .A .B .yes .yes .yes .yes).clause = .failed ∧
      assessSubstitution .g396 .F .I .yes .yes .yes .yes =
        ⟨.failed, .met, .failed, .met, .met, .met⟩ ∧
      (assessSubstitution .h396 .E .I .yes .yes .no .yes).timing = .failed ∧
      assessSubstitution .h396 .E .I .yes .yes .no .no =
        ⟨.pending, .met, .met, .met, .met, .pending⟩ ∧
      assessSubstitution .f396 .A .B .yes .unknown .yes .yes =
        ⟨.unknown, .met, .met, .met, .unknown, .met⟩ ∧
      (assessSubstitution .f396 .A .B .conflict .yes .yes .yes).overall = .inconsistent ∧
      assessSubstitution .f396 .A .B .yes .yes .conflict .yes =
        ⟨.inconsistent, .met, .met, .met, .met, .inconsistent⟩ ∧
      (assessSubstitution .f396 .A .B .unknown .yes .no .no).overall = .unknown ∧
      (assessSubstitution .f396 .A .B .yes .yes .no .unknown).timing = .unknown := by
  decide +kernel

/-! ## The parallel procedure for I following E -/

theorem parallel_cases :
    assessParallel .E .I .yes 700 .yes .yes .no = .met ∧
      assessParallel .E .I .yes 2499 .yes .yes .no = .met ∧
      assessParallel .E .I .yes 699 .yes .yes .no = .outOfScope ∧ geometryOf 699 = .single ∧
      assessParallel .E .I .yes 2500 .yes .yes .no = .outOfScope ∧ geometryOf 2500 = .wide ∧
      assessParallel .E .I .yes 1000 .no .yes .no = .failed ∧
      assessParallel .E .I .yes 1000 .yes .yes .yes = .failed ∧
      assessParallel .E .I .yes 1000 .yes .unknown .no = .unknown ∧
      assessParallel .D .I .yes 1000 .yes .yes .no = .outOfScope ∧
      assessParallel .E .I .unknown 1000 .yes .yes .no = .unknown ∧
      assessParallel .E .I .conflict 1000 .yes .yes .no = .inconsistent ∧
      assessParallel .E .I .yes 1000 .yes .yes .unknown = .unknown ∧
      assessParallel .E .I .yes 1000 .conflict .yes .no = .inconsistent := by
  decide +kernel

/-! ## Notification of a hold -/

def target : UInt64 := 7

def visit : UInt64 := 2

def notes (ns : List Note) : Bool := ns.any (isSpecific target visit)

/-- Only a specific hold-for-wake notification to the affected aircraft on that visit counts. -/
theorem notification_cases :
    notes [⟨.holdForWake, 7, 2⟩] = true ∧ notes [⟨.trafficAdvisory, 7, 2⟩] = false ∧
      notes [⟨.holdForWake, 8, 2⟩] = false ∧ notes [⟨.holdForWake, 7, 1⟩] = false ∧
      notes [⟨.other, 7, 2⟩, ⟨.trafficAdvisory, 7, 2⟩] = false ∧
      assessNotice .yes (notes [⟨.holdForWake, 7, 2⟩]) .no .yes = .met ∧
      assessNotice .yes (notes [⟨.trafficAdvisory, 7, 2⟩]) .yes .yes = .pending ∧
      assessNotice .yes (notes [⟨.trafficAdvisory, 7, 2⟩]) .no .yes = .failed ∧
      assessNotice .yes (notes []) .no .no = .unknown ∧
      assessNotice .no (notes []) .no .yes = .outOfScope ∧
      assessNotice .unknown (notes []) .no .yes = .unknown ∧
      assessNotice .yes (notes []) .no .conflict = .inconsistent ∧
      assessNotice .conflict (notes []) .no .yes = .inconsistent := by
  decide +kernel

end Demos.ATC.RadarWake.Cases
