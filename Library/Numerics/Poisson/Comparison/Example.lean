module

public import Library.Numerics.Poisson.Comparison.Proof
public import Library.Numerics.Poisson.Example
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
The checker on literal inputs, evaluated by the kernel.  The main example is the forcing 2 on four
cells of `[0, 1]`, whose solution with zero boundary values is `x (1 - x)`
(`Library.Numerics.Poisson.example_solves`), the candidate `v = (17 / 16) x (1 - x)`, whose error is
`x (1 - x) / 16`, at most `1 / 64`, and the proposals `(1 ± 2^-20) x (1 - x)` at the nodes.  The
kernel finds status 0 (`example_accepted`), and `poissonCompare_certified` then bounds the
candidate's distance from every solution by the reported bound, at most `1 / 50`, and brackets
every solution between the proposals at the nodes (`example_certified`, `example_solution`).

The other inputs change one part of the main example: arrays of the wrong size (status 1), an
interior proposal of `U` below or of `L` above the solution (status 4 at that node), proposals
that break each of the four boundary inequalities (status 1), a candidate whose value `5 / 256`
at the node 0 alone makes `B` exceed `1 / 50` (status 2), and overflows in a forcing sum, in `R`,
in a second difference, and in `B` (status 3).  Two inputs on one cell give bounds on the two sides of `1 / 50`: the largest binary64 number at or
below it (status 0) and the next one, `0.02` (status 2).  An input with interval enclosures, a
negative solution, and a nonconstant forcing gets status 0.  The kernel evaluates
`Float.toUInt64` and `LeanExe.loop` through definitions that a module file sees only with the two
`import all` lines.
-/

namespace Library.Numerics.Poisson.Comparison

open Set
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### The main example -/

/-- The forcing 2 on each of four cells. -/
def exA : Array Float := #[2.0, 2.0, 2.0, 2.0]

/-- The second derivative `-17 / 8` of the candidate on each cell. -/
def exD : Array Float := #[-2.125, -2.125, -2.125, -2.125]

/-- The candidate `(17 / 16) x (1 - x)` at the nodes `0, 1/4, 1/2, 3/4, 1`, exactly. -/
def exV : Array Float := #[0.0, 0.19921875, 0.265625, 0.19921875, 0.0]

/-- The proposals `(1 - 2^-20) x (1 - x)` at the nodes, exactly. -/
def exLo : Array Float := #[0.0, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0]

/-- The proposals `(1 + 2^-20) x (1 - x)` at the nodes, exactly. -/
def exUp : Array Float := #[0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0]

/-- The kernel accepts the main example. -/
theorem example_accepted : (poissonCompare exA exA exD exD exV exV exLo exUp).status = 0 := by
  decide +kernel

theorem value_of_scaled {x : Float} {n : ℤ} (h : Wasm.IEEE64.scaledValue x.toBits = n) :
    value x.toBits = n / 2 ^ 1074 := by
  simp only [value, h]

theorem exA_val (j : ℕ) (hj : j < 4) : val exA j = 2 := by
  have h2 : value (2.0 : Float).toBits = 2 := by
    rw [value_of_scaled (n := 2 ^ 1075) (by decide +kernel)]; norm_num
  interval_cases j <;> exact h2

theorem exD_val (j : ℕ) (hj : j < 4) : val exD j = -17 / 8 := by
  have h2 : value (-2.125 : Float).toBits = -17 / 8 := by
    rw [value_of_scaled (n := -(17 * 2 ^ 1071)) (by decide +kernel)]; norm_num
  interval_cases j <;> exact h2

theorem exV_val (i : ℕ) (hi : i ≤ 4) : val exV i = 17 / 16 * ((i / 4 : ℝ) * (1 - i / 4)) := by
  have h0 : value (0.0 : Float).toBits = 0 := Library.Numerics.Interval.zero_lit_value.2
  have h1 : value (0.19921875 : Float).toBits = 51 / 256 := by
    rw [value_of_scaled (n := 51 * 2 ^ 1066) (by decide +kernel)]; norm_num
  have h2 : value (0.265625 : Float).toBits = 17 / 64 := by
    rw [value_of_scaled (n := 17 * 2 ^ 1068) (by decide +kernel)]; norm_num
  interval_cases i
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h1.trans (by norm_num)
  · exact h0.trans (by norm_num)

/-- The candidate's derivatives at every real point. -/
theorem candidate_derivs :
    (∀ x : ℝ, HasDerivAt (fun x => 17 / 16 * (x * (1 - x))) (17 / 16 * (1 - 2 * x)) x) ∧
      ∀ x : ℝ, HasDerivAt (fun x : ℝ => 17 / 16 * (1 - 2 * x)) (-17 / 8) x := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h := ((hasDerivAt_id' x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))).const_mul
      (17 / 16 : ℝ)
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  · have h := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).const_mul
      (17 / 16 : ℝ)
    convert h using 1
    ring

/-- The arrays of the main example enclose the forcing 2 and the candidate. -/
theorem example_enclosures :
    Enclosures exA exA exD exD exV exV (fun _ => 2) (fun x => 17 / 16 * (x * (1 - x))) := by
  obtain ⟨d1, d2⟩ := candidate_derivs
  have hs : (exA.size : ℝ) = 4 := by norm_num [exA]
  have hn : exA.size = 4 := rfl
  have dd : ∀ x, deriv (deriv fun x : ℝ => 17 / 16 * (x * (1 - x))) x = -17 / 8 :=
    deriv_deriv_of_hasDerivAt d1 d2
  refine ⟨fun j hj x _ => ?_, fun j _ => RegularOn.of_hasDerivAt d1 d2, fun j hj x _ => ?_,
    fun i hi => ?_⟩
  · rw [hn] at hj
    rw [exA_val j hj]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hn] at hj
    rw [exD_val j hj, dd]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hn] at hi
    rw [hs, exV_val i hi]
    exact ⟨le_rfl, le_rfl⟩

/-- Every solution of `-u'' = 2` on `(0, 1)` with zero boundary values lies between the main
example's proposals at the nodes and within the reported bound of the candidate
`(17 / 16) x (1 - x)` on `[0, 1]`, and the bound is finite and at most `1 / 50`. -/
theorem example_certified :
    Finite (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits ∧
      50 * value (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits ≤ 1 ∧
      ∀ u : ℝ → ℝ, Library.Numerics.Poisson.Solves 1 (fun _ => 2) 0 0 u →
        (∀ i ≤ 4, val exLo i ≤ u ((i : ℝ) / 4) ∧ u ((i : ℝ) / 4) ≤ val exUp i) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, |17 / 16 * (x * (1 - x)) - u x| ≤
          value (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits := by
  obtain ⟨fB, hc, h0, -⟩ := poissonCompare_certified (aLo := exA) (aHi := exA) (dLo := exD)
    (dHi := exD) (vLo := exV) (vHi := exV) (lo := exLo) (up := exUp) (by decide)
    (Or.inl example_accepted)
  have hs : (exA.size : ℝ) = 4 := by norm_num [exA]
  refine ⟨fB, h0 example_accepted, fun u hu => ?_⟩
  obtain ⟨hn, hb⟩ := hc _ u _ example_enclosures hu
  rw [hs] at hn
  exact ⟨hn, hb⟩

/-- The certificate with the actual solution `x (1 - x)` (`Library.Numerics.Poisson.example_solves`):
the proposals bracket it at the nodes, the candidate lies within the reported bound of it on
`[0, 1]`, and the bound lies between the candidate's largest error `1 / 64`, at `1 / 2`, and
`1 / 50`. -/
theorem example_solution :
    (∀ i ≤ 4, val exLo i ≤ (i : ℝ) / 4 * (1 - (i : ℝ) / 4) ∧
      (i : ℝ) / 4 * (1 - (i : ℝ) / 4) ≤ val exUp i) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |17 / 16 * (x * (1 - x)) - x * (1 - x)| ≤
      value (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits) ∧
    1 / 64 ≤ value (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits ∧
    50 * value (poissonCompare exA exA exD exD exV exV exLo exUp).bound.toBits ≤ 1 := by
  obtain ⟨-, h50, hc⟩ := example_certified
  obtain ⟨hn, hb⟩ := hc _ Library.Numerics.Poisson.example_solves
  have h := hb (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h
  exact ⟨hn, hb, by linarith, h50⟩

/-! ### Rejected inputs -/

/-- An interior proposal below the solution: `U` at `1 / 2` lowered to `1 / 4 - 2^-23`. -/
def exUpLow : Array Float :=
  #[0.0, 0.18750017881393433, 0.24999988079071045, 0.18750017881393433, 0.0]

/-- The lowered proposal fails its comparison at node 2, with accepted intervals: status 4. -/
theorem example_unconfirmed :
    (poissonCompare exA exA exD exD exV exV exLo exUpLow).status = 4 ∧
      (poissonCompare exA exA exD exD exV exV exLo exUpLow).node = 2 := by
  decide +kernel

/-- The lowered proposal lies below the solution `x (1 - x)` at `1 / 2`. -/
theorem example_unconfirmed_wrong : val exUpLow 2 < (2 / 4 : ℝ) * (1 - 2 / 4) := by
  have h : val exUpLow 2 = 2097151 / 8388608 := by
    unfold val
    rw [show exUpLow[2]! = 0.24999988079071045 from rfl,
      value_of_scaled (n := 2097151 * 2 ^ 1051) (by decide +kernel)]
    norm_num
  rw [h]
  norm_num

/-- An interior proposal above the solution: `L` at `1 / 2` raised to `1 / 4 + 2^-23`. -/
def exLoHigh : Array Float :=
  #[0.0, 0.18749982118606567, 0.25000011920928955, 0.18749982118606567, 0.0]

/-- The raised proposal fails the lower comparison at node 2, with accepted intervals: status 4. -/
theorem example_unconfirmed_lower :
    (poissonCompare exA exA exD exD exV exV exLoHigh exUp).status = 4 ∧
      (poissonCompare exA exA exD exD exV exV exLoHigh exUp).node = 2 := by
  decide +kernel

/-- The raised proposal lies above the solution `x (1 - x)` at `1 / 2`. -/
theorem example_unconfirmed_lower_wrong : (2 / 4 : ℝ) * (1 - 2 / 4) < val exLoHigh 2 := by
  have h : val exLoHigh 2 = 2097153 / 8388608 := by
    unfold val
    rw [show exLoHigh[2]! = 0.25000011920928955 from rfl,
      value_of_scaled (n := 2097153 * 2 ^ 1051) (by decide +kernel)]
    norm_num
  rw [h]
  norm_num

/-- A proposal with `L 0 = 2^-10 > 0`, with `U 0 = 2^-9`, so that the order `L ≤ U` holds. -/
def exLoLeft : Array Float :=
  #[0.0009765625, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0]

def exUpLeft : Array Float :=
  #[0.001953125, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0]

/-- A proposal with `U 4 = -2^-10 < 0`, with `L 4 = -2^-9`. -/
def exLoRight : Array Float :=
  #[0.0, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, -0.001953125]

def exUpRight : Array Float :=
  #[0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, -0.0009765625]

/-- A proposal with `U 0 = -2^-10 < 0`, with `L 0 = -2^-9`. -/
def exLoLeftNeg : Array Float :=
  #[-0.001953125, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0]

def exUpLeftNeg : Array Float :=
  #[-0.0009765625, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0]

/-- A proposal with `L 4 = 2^-10 > 0`, with `U 4 = 2^-9`. -/
def exLoRightPos : Array Float :=
  #[0.0, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0009765625]

def exUpRightPos : Array Float :=
  #[0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.001953125]

/-- Proposals that break each of the four boundary inequalities are invalid: status 1. -/
theorem example_boundary_proposals :
    (poissonCompare exA exA exD exD exV exV exLoLeft exUpLeft).status = 1 ∧
      (poissonCompare exA exA exD exD exV exV exLoLeftNeg exUpLeftNeg).status = 1 ∧
      (poissonCompare exA exA exD exD exV exV exLoRight exUpRight).status = 1 ∧
      (poissonCompare exA exA exD exD exV exV exLoRightPos exUpRightPos).status = 1 := by
  decide +kernel

/-- Malformed arrays: three forcing words for four cells of the others, and four node words for
four cells.  Both are invalid: status 1. -/
theorem example_malformed :
    (poissonCompare #[2.0, 2.0, 2.0] exA exD exD exV exV exLo exUp).status = 1 ∧
      (poissonCompare exA exA exD exD #[0.0, 0.19921875, 0.265625, 0.19921875] exV exLo
        exUp).status = 1 := by
  decide +kernel

/-- The candidate `(17 / 16) x (1 - x) + (5 / 256) max(0, 1 - 4 x)` at the nodes.  It differs
from the main example's candidate only at the node 0, where its value is `5 / 256`, and its second
derivative inside each cell is the main example's; its kink at `1 / 4` lies at a node. -/
def exVLeft : Array Float := #[0.01953125, 0.19921875, 0.265625, 0.19921875, 0.0]

/-- The candidate's boundary value at 0 enters `E`: `E ≥ 5 / 256`, and the bound exceeds `1 / 50`
(status 2), where the main example, which differs only at that node, is accepted. -/
theorem example_boundary_candidate :
    (poissonCompare exA exA exD exD exVLeft exVLeft exLo exUp).status = 2 ∧
      5 / 256 ≤ value (poissonCompare exA exA exD exD exVLeft exVLeft exLo exUp).nodal.toBits := by
  have hst : (poissonCompare exA exA exD exD exVLeft exVLeft exLo exUp).status = 2 := by
    decide +kernel
  refine ⟨hst, ?_⟩
  have hs := poissonCompare_sound (aLo := exA) (aHi := exA) (dLo := exD) (dHi := exD)
    (vLo := exVLeft) (vHi := exVLeft) (lo := exLo) (up := exUp) (by decide)
  obtain ⟨-, -, -, -, -, -, -, -, h02, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, hE, -⟩ := h02 (Or.inr hst)
  have e := (hE 0 (by decide)).1
  have v1 : val exVLeft 0 = 5 / 256 := by
    unfold val
    rw [show exVLeft[0]! = 0.01953125 from rfl, value_of_scaled (n := 5 * 2 ^ 1066) (by decide +kernel)]
    norm_num
  have v0 : val exLo 0 = 0 := by
    unfold val
    rw [show exLo[0]! = 0.0 from rfl]
    exact Library.Numerics.Interval.zero_lit_value.2
  rw [v1, v0] at e
  linarith

/-- Overflows: forcing enclosures whose sum overflows at node 1 of two cells (status 3, node 1)
and in `R` on one cell (status 3, node 0); a proposal whose double overflows in the second
difference at node 1 (status 3, node 1); and words `E` and `R` near `1.7e308` whose bound `B`
overflows (status 3, node 0). -/
theorem example_overflow :
    (poissonCompare #[0.0, 0.0] #[1.7e308, 1.7e308] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0, 0.0]
        #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0]).status = 3 ∧
      (poissonCompare #[0.0, 0.0] #[1.7e308, 1.7e308] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0, 0.0]
        #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0]).node = 1 ∧
      (poissonCompare #[0.0] #[1.7e308] #[0.0] #[1.7e308] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0]
        #[0.0, 0.0]).status = 3 ∧
      (poissonCompare #[0.0] #[1.7e308] #[0.0] #[1.7e308] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0]
        #[0.0, 0.0]).node = 0 ∧
      (poissonCompare #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0, 0.0]
        #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] #[0.0, 1.7e308, 0.0]).status = 3 ∧
      (poissonCompare #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0] #[0.0, 0.0, 0.0]
        #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] #[0.0, 1.7e308, 0.0]).node = 1 ∧
      (poissonCompare #[0.0] #[0.0] #[0.0] #[1.7e308] #[0.0, 0.0] #[1.7e308, 0.0] #[0.0, 0.0]
        #[0.0, 0.0]).status = 3 ∧
      (poissonCompare #[0.0] #[0.0] #[0.0] #[1.7e308] #[0.0, 0.0] #[1.7e308, 0.0] #[0.0, 0.0]
        #[0.0, 0.0]).node = 0 := by
  decide +kernel

/-! ### The exact threshold -/

/-- The zero problem on one cell with the candidate `w (1 - x)`, enclosed at 0 by the word `w`.
The steps of `E`, `R`, and `B` move `w` up by two binary64 steps. -/
def thresholdRun (w : Float) : Report :=
  poissonCompare #[0.0] #[0.0] #[0.0] #[0.0] #[w, 0.0] #[w, 0.0] #[0.0, 0.0] #[0.0, 0.0]

/-- `B` is the largest binary64 number at or below `1 / 50`: status 0. -/
theorem threshold_below :
    (thresholdRun 0.01999999999999999).status = 0 ∧
      (thresholdRun 0.01999999999999999).bound.toBits = 0x3F947AE147AE147A := by
  decide +kernel

/-- `B` is the next binary64 number, `0.02`, above `1 / 50`: status 2. -/
theorem threshold_above :
    (thresholdRun 0.019999999999999993).status = 2 ∧
      (thresholdRun 0.019999999999999993).bound.toBits = 0x3F947AE147AE147B := by
  decide +kernel

/-! ### Interval enclosures, a negative solution, and a nonconstant forcing -/

/-- Interval enclosures, a negative solution, and a nonconstant forcing get status 0.  The arrays
were computed, with the method of `problem` in `tests/poissoncmp/check.py`, for the forcing
`-2 - x / 8` on four cells, the candidate `u + x (1 - x) / 64` with the solution
`u = x² + x³ / 48 - 49 x / 48`, node enclosures of width about `2^-29`, and proposals from the
discrete systems with a margin of `2^-20 h²`, rounded outward; the theorem states only the
status. -/
theorem example_intervals :
    (poissonCompare #[-2.03125, -2.0625, -2.09375, -2.125] #[-2.0, -2.03125, -2.0625, -2.09375]
      #[1.96875, 2.0, 2.03125, 2.0625] #[2.0, 2.03125, 2.0625, 2.09375]
      #[-9.313225746154785e-10, -0.18945312593132257, -0.2539062509313226, -0.19140625093132257,
        -9.313225746154785e-10]
      #[9.313225746154785e-10, -0.18945312406867743, -0.2539062490686774, -0.19140624906867743,
        9.313225746154785e-10]
      #[0.0, -0.19384774565696716, -0.25976574420928955, -0.19580087065696716, 0.0]
      #[0.0, -0.19091787934303284, -0.25585925579071045, -0.19287100434303284, 0.0]).status = 0 := by
  decide +kernel

end Library.Numerics.Poisson.Comparison
