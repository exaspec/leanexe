module

public import Library.Numerics.Interval.Cells.Program
public import Library.Numerics.Interval.Proof

@[expose] public section

/-!
The specification of the cell family over the reals.  The words of the input are exact reals through
`CodeLib.IEEE64.value`.  Cell `i` is the closed interval `[x_i, x_{i+1}]` of the node values, and a
real function `f` meets the certificate, `Fits`, when its value at each cell's left node lies in the
cell's value interval and its value at each `t` of the cell differs from that value by at most
`M_i (t - x_i)`.  `Valid` states the input that the programs accept, `QueryOk` the queries of
`regionBound`, `Near` the position of a computed interval against the exact symmetric bound, and
`Moderate` magnitudes under which no step overflows.  `CellBoundsSpec`, `RegionBoundSpec`,
`SlopeSpec`, and `SpreadSpec` are the relations of the master theorems.  `cellSpread` is the width
`hi_i - lo_i + 2 M_i h_i` of the exact bound of cell `i`, whose largest value over the cells is the
robustness bound (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Appendix F).
-/

namespace Library.Numerics.Interval.Cells

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval

/-- The real value of element `i` of an array of binary64 words; 0 past the end. -/
noncomputable def val (a : Array Float) (i : ℕ) : ℝ := value a[i]!.toBits

/-- Valid input of `n = lo.size` cells: at least one cell, `n + 1` finite nodes in nondecreasing
order, and for each cell finite ends `lo_i ≤ hi_i` and a finite slope bound `M_i ≥ 0`. -/
def Valid (x lo hi m : Array Float) : Prop :=
  0 < lo.size ∧ x.size = lo.size + 1 ∧ hi.size = lo.size ∧ m.size = lo.size ∧
    (∀ j ≤ lo.size, Finite x[j]!.toBits) ∧
    ∀ i < lo.size, val x i ≤ val x (i + 1) ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits ∧
      val lo i ≤ val hi i ∧ Finite m[i]!.toBits ∧ 0 ≤ val m i

/-- The real function `f` meets the certificate: for each cell `i`, `lo_i ≤ f x_i ≤ hi_i`, and
`|f t - f x_i| ≤ M_i (t - x_i)` for every real `t` of `[x_i, x_{i+1}]`. -/
def Fits (x lo hi m : Array Float) (f : ℝ → ℝ) : Prop :=
  ∀ i < lo.size, val lo i ≤ f (val x i) ∧ f (val x i) ≤ val hi i ∧
    ∀ t, val x i ≤ t → t ≤ val x (i + 1) → |f t - f (val x i)| ≤ val m i * (t - val x i)

/-- A query `[a, b]` of finite words inside `[x_0, x_n]`. -/
def QueryOk (x : Array Float) (n : ℕ) (a b : Float) : Prop :=
  Finite a.toBits ∧ Finite b.toBits ∧ val x 0 ≤ value a.toBits ∧ value a.toBits ≤ value b.toBits ∧
    value b.toBits ≤ val x n

/-- The rule by which `regionBound` selects cell `i` of `n` for the query `[a, b]`: the cell starts
at or below `b`, and it ends above `a` or is the last cell.  A point at an inner node therefore
takes the cell to its right, and the right end of the mesh the last cell. -/
def Selected (x : Array Float) (n i : ℕ) (a b : ℝ) : Prop :=
  val x i ≤ b ∧ (a < val x (i + 1) ∨ i + 1 = n)

/-- The allowance for outward rounding of the bound `v ± s d`: `2^-49 (|v| + s d) + 2^-1072 (s + 1)`. -/
noncomputable def slack (v s d : ℝ) : ℝ := (|v| + s * d) / 2 ^ 49 + (s + 1) / 2 ^ 1072

/-- The words `L` and `U` are finite, `[L, U]` holds the exact bound `[l - s d, u + s d]`, and each
end lies within `slack` of the exact end. -/
def Near (L U : Float) (l u s d : ℝ) : Prop :=
  Finite L.toBits ∧ Finite U.toBits ∧
    l - s * d - slack l s d ≤ value L.toBits ∧ value L.toBits ≤ l - s * d ∧
    u + s * d ≤ value U.toBits ∧ value U.toBits ≤ u + s * d + slack u s d

/-- Magnitudes under which no outward step overflows: nodes and slope bounds at most `2^440`, value
ends at most `2^890`. -/
def Moderate (x lo hi m : Array Float) : Prop :=
  (∀ j ≤ lo.size, |val x j| ≤ 2 ^ 440) ∧
    ∀ i < lo.size, val m i ≤ 2 ^ 440 ∧ |val lo i| ≤ 2 ^ 890 ∧ |val hi i| ≤ 2 ^ 890

/-- The relation of `cellBounds`: the status is 0, 1, or 3; status 1 means invalid input; an
accepted result has an interval for each cell that holds the exact bound
`[lo_i - M_i h_i, hi_i + M_i h_i]`, `h_i = x_{i+1} - x_i`, within `slack`, and that contains
`f t` for every real `t` of the cell and every `f` that meets the certificate; valid input of
moderate magnitude is accepted. -/
def CellBoundsSpec (x lo hi m : Array Float) (r : CellEnclosures) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬Valid x lo hi m) ∧
  (r.status = 0 → Valid x lo hi m ∧ r.lo.size = lo.size ∧ r.hi.size = lo.size ∧
    ∀ i < lo.size,
      Near r.lo[i]! r.hi[i]! (val lo i) (val hi i) (val m i) (val x (i + 1) - val x i) ∧
      ∀ f, Fits x lo hi m f → ∀ t, val x i ≤ t → t ≤ val x (i + 1) →
        value r.lo[i]!.toBits ≤ f t ∧ f t ≤ value r.hi[i]!.toBits) ∧
  (Valid x lo hi m → Moderate x lo hi m → r.status = 0)

/-- The relation of `regionBound`: the status is 0, 1, 2, or 3; status 1 means invalid input and
status 2 valid input with an invalid query; an accepted result is a finite ordered interval that
contains `f t` for every real `t` of `[a, b]` and every `f` that meets the certificate and holds
the exact bound `[lo_i - M_i d_i, hi_i + M_i d_i]` of every cell that `Selected` admits, over the
distance `d_i = min(b, x_{i+1}) - x_i`, with its lower end within `slack` below the exact lower
bound of some such cell and its upper end within `slack` above the exact upper bound of some such
cell; a valid query on valid input of moderate magnitude is accepted. -/
def RegionBoundSpec (x lo hi m : Array Float) (a b : Float) (r : Enclosure) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬Valid x lo hi m) ∧
  (r.status = 2 ↔ Valid x lo hi m ∧ ¬QueryOk x lo.size a b) ∧
  (r.status = 0 → Valid x lo hi m ∧ QueryOk x lo.size a b ∧ Finite r.lo.toBits ∧
    Finite r.hi.toBits ∧ value r.lo.toBits ≤ value r.hi.toBits ∧
    (∀ f, Fits x lo hi m f → ∀ t, value a.toBits ≤ t → t ≤ value b.toBits →
      value r.lo.toBits ≤ f t ∧ f t ≤ value r.hi.toBits) ∧
    (∀ i < lo.size, Selected x lo.size i (value a.toBits) (value b.toBits) →
      value r.lo.toBits ≤ val lo i - val m i * (min (value b.toBits) (val x (i + 1)) - val x i) ∧
      val hi i + val m i * (min (value b.toBits) (val x (i + 1)) - val x i) ≤ value r.hi.toBits) ∧
    (∃ i < lo.size, Selected x lo.size i (value a.toBits) (value b.toBits) ∧
      val lo i - val m i * (min (value b.toBits) (val x (i + 1)) - val x i) -
        slack (val lo i) (val m i) (min (value b.toBits) (val x (i + 1)) - val x i) ≤
          value r.lo.toBits) ∧
    (∃ i < lo.size, Selected x lo.size i (value a.toBits) (value b.toBits) ∧
      value r.hi.toBits ≤ val hi i + val m i * (min (value b.toBits) (val x (i + 1)) - val x i) +
        slack (val hi i) (val m i) (min (value b.toBits) (val x (i + 1)) - val x i))) ∧
  (Valid x lo hi m → QueryOk x lo.size a b → Moderate x lo hi m → r.status = 0)

/-- An accepted interval with finite ordered ends. -/
def Proper (d : Interval) : Prop :=
  d.status = 0 ∧ Finite d.lo.toBits ∧ Finite d.hi.toBits ∧ value d.lo.toBits ≤ value d.hi.toBits

/-- The relation of `slope`: for an accepted interval `d` with finite ordered ends, the result is
finite, equals `max (-d.lo) d.hi`, and bounds `|y|` for every `y` of `d`; for any other `d`, it is
-1. -/
def SlopeSpec (d : Interval) (s : Float) : Prop :=
  (Proper d → Finite s.toBits ∧ value s.toBits = max (-value d.lo.toBits) (value d.hi.toBits) ∧
      ∀ y, Contains d y → |y| ≤ value s.toBits) ∧
  (¬Proper d → value s.toBits = -1)

/-- The width `hi_i - lo_i + 2 M_i h_i` of the exact bound `[lo_i - M_i h_i, hi_i + M_i h_i]` of
cell `i`, `h_i = x_{i+1} - x_i`; its largest value over the cells is the robustness bound. -/
noncomputable def cellSpread (x lo hi m : Array Float) (i : ℕ) : ℝ :=
  val hi i - val lo i + 2 * val m i * (val x (i + 1) - val x i)

/-- The relation of `spread`: the status is 0, 1, or 3; status 1 means invalid input; an accepted
result is a finite word at least `cellSpread` of every cell, so at least the spread
`max_i (hi_i - lo_i + 2 M_i h_i)`; it bounds `|f t - g t|` for every real `t` of `[x_0, x_n]` and any
two functions `f` and `g` that meet the certificate; it lies within one outward rounding of the
width of some cell's enclosure, whose ends lie within `slack` of the exact ends; valid input of
moderate magnitude is accepted. -/
def SpreadSpec (x lo hi m : Array Float) (r : Spread) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬Valid x lo hi m) ∧
  (r.status = 0 → Valid x lo hi m ∧ Finite r.value.toBits ∧
    (∀ i < lo.size, cellSpread x lo hi m i ≤ value r.value.toBits) ∧
    (∀ f g, Fits x lo hi m f → Fits x lo hi m g → ∀ t, val x 0 ≤ t → t ≤ val x lo.size →
      |f t - g t| ≤ value r.value.toBits) ∧
    ∃ i < lo.size, value r.value.toBits ≤
      (cellSpread x lo hi m i + slack (val lo i) (val m i) (val x (i + 1) - val x i) +
        slack (val hi i) (val m i) (val x (i + 1) - val x i)) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) ∧
  (Valid x lo hi m → Moderate x lo hi m → r.status = 0)

end Library.Numerics.Interval.Cells
