module

public import Library.Numerics.Poisson.Rectangle.Checker.Accept
public import Library.Numerics.Poisson.Checker.Proof
public import Library.Numerics.Interval.Cells.RealProof

@[expose] public section

/-!
The two-dimensional checker against `CheckSpec2`.  The loops of `interiorBound` and `edgeBound`
conjoin a flag with the acceptance of each slope bound and keep the largest bound (`maxLoop`).
With the flag set, every box `[x_i, x_{i+1}] × [y_j, y_{j+1}]` has a nonnegative slope bound at
most the loop's word, and the cells of the mesh cover each interval (`cover` of the cell family), so
the residual's enclosure on the box containing a point bounds it there (`interior_bound`).  The
four edges are covered by the cells of the other variable, the corners included
(`edge_bound`).  `finish_bounds` of the one-dimensional checker bounds the result with
`L = min(Lx, Ly)`, and from the residual and boundary bounds `poisson2_stability` bounds the
distance to every solution (`poissonCheck2_sound`).  The coefficient arrays have fewer than `2^63`
elements and each mesh fewer than `2^32`, so that the count of boxes is a word.
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Interval.Cells (val cover size_word idx idx1 slope)
open LeanExe.Dialect
open Library.Numerics.Polynomial (encloses_point)
open Library.Numerics.Poisson.Checker (Report finish slope_bound coeffsOk_iff meshOk_iff
  finish_bounds finish_accepts make_bounded zero_bounded)
open Library.Numerics.Polynomial (Bounded point_bounded)

set_option exponentiation.threshold 4096
open Library.Numerics.Poisson.Rectangle (Solves2 laplacian OnBoundary poisson2_stability)

/-! ### Loops that keep the largest bound -/

/-- A loop whose step conjoins its flag with `ok k` and takes the larger of its word and `w k`,
where `ok k` makes `w k` finite.  When the final flag is set, the initial flag was set, the final
word is finite and at least the initial word, and every index below the count has `ok k` and
`w k` at most the final word. -/
theorem maxLoop {n : UInt64} {p : Bool × Float} {ok : UInt64 → Bool} {w : UInt64 → Float}
    (hw : ∀ k, ok k = true → Finite (w k).toBits) (hp : p.1 = true → Finite p.2.toBits)
    (h : (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).1 = true) :
    p.1 = true ∧
      Finite (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).2.toBits ∧
      value p.2.toBits ≤
        value (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).2.toBits ∧
      ∀ k < n.toNat, ok (UInt64.ofNat k) = true ∧ value (w (UInt64.ofNat k)).toBits ≤
        value (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).2.toBits := by
  have := loop_induction (n := n) (init := p)
    (f := fun k acc => (acc.1 && ok k, fmax acc.2 (w k)))
    (fun j acc => acc.1 = true → p.1 = true ∧ Finite acc.2.toBits ∧
      value p.2.toBits ≤ value acc.2.toBits ∧
      ∀ k < j, ok (UInt64.ofNat k) = true ∧ value (w (UInt64.ofNat k)).toBits ≤ value acc.2.toBits)
    (fun h => ⟨h, hp h, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    (fun j acc _ ih hacc => by
      simp only [Bool.and_eq_true] at hacc
      obtain ⟨h1, h2⟩ := hacc
      obtain ⟨hp1, fa, le0, hk⟩ := ih h1
      obtain ⟨fm, vm⟩ := fmax_value fa (hw _ h2)
      dsimp only
      rw [vm]
      refine ⟨hp1, fm, le0.trans (le_max_left _ _), fun k hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact ⟨(hk k hk').1, (hk k hk').2.trans (le_max_left _ _)⟩
      · exact ⟨h2, le_max_right _ _⟩)
  exact this h

/-- Two accepted slope bounds: their larger is finite and at least each. -/
theorem pair_bound {d0 d1 : Interval}
    (h : (decide ((0.0 : Float) ≤ slope d0) && decide ((0.0 : Float) ≤ slope d1)) = true) :
    Finite (fmax (slope d0) (slope d1)).toBits ∧ (0.0 : Float) ≤ slope d0 ∧
      (0.0 : Float) ≤ slope d1 ∧
      value (slope d0).toBits ≤ value (fmax (slope d0) (slope d1)).toBits ∧
      value (slope d1).toBits ≤ value (fmax (slope d0) (slope d1)).toBits := by
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
  have h0 := of_decide_eq_true h0
  have h1 := of_decide_eq_true h1
  obtain ⟨fm, vm⟩ := fmax_value (slope_bound h0).1 (slope_bound h1).1
  rw [vm]
  exact ⟨fm, h0, h1, le_max_left _ _, le_max_right _ _⟩

/-! ### Meshes -/

theorem mesh_toNat {x : Array Float} (hx : x.size < 2 ^ 63) (h2 : 2 ≤ x.size) :
    (x.size.toUInt64 - 1).toNat = x.size - 1 := by
  have hs := size_word hx
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl

/-- Every point of `[0, L]` lies in a cell of a mesh of `[0, L]`. -/
theorem mesh_cover {x : Array Float} {L : Float} (m : Mesh x L) {t : ℝ}
    (ht : t ∈ Icc 0 (value L.toBits)) :
    ∃ i < x.size - 1, val x i ≤ t ∧ t ≤ val x (i + 1) := by
  obtain ⟨m2, -, mono, x0, xL⟩ := m
  exact cover (by omega) (fun i hi => mono i (by omega)) (by rw [x0]; exact ht.1)
    (by rw [xL]; exact ht.2)

/-- The interval of a cell encloses its points. -/
theorem make_encloses {x : Array Float} {i : ℕ} {t : ℝ} (h1 : val x i ≤ t)
    (h2 : t ≤ val x (i + 1)) : Encloses (make x[i]! x[i + 1]!) t :=
  fun hs => (make_sound hs).2.2.2 t h1 h2

/-! ### The boxes -/

/-- The slope bound of the residual's interval on box `k` of `interiorBound`. -/
def boxSlope (R : Array Interval) (n : UInt64) (x y : Array Float) (k : UInt64) : Float :=
  slope (horner2 R n (make x[(k / (y.size.toUInt64 - 1)).toNat]!
      x[(k / (y.size.toUInt64 - 1) + 1).toNat]!)
    (make y[(k % (y.size.toUInt64 - 1)).toNat]! y[(k % (y.size.toUInt64 - 1) + 1).toNat]!))

theorem interiorBound_eq (R : Array Interval) (n : UInt64) (x y : Array Float) :
    interiorBound R n x y =
      LeanExe.loop ((x.size.toUInt64 - 1) * (y.size.toUInt64 - 1)) (true, 0.0) fun k acc =>
        (acc.1 && decide ((0.0 : Float) ≤ boxSlope R n x y k), fmax acc.2 (boxSlope R n x y k)) :=
  rfl

/-- **The residual on the rectangle.**  When `interiorBound` sets its flag, its word is finite and
nonnegative and bounds `|-Δv - a|` at every point of `[0, Lx] × [0, Ly]`. -/
theorem interior_bound {R : Array Interval} {a v x y : Array Float} {n : UInt64} {Lx Ly : Float}
    (hn : n.toNat ≤ 2 ^ 16) (hR : Encloses2 R n.toNat (rc2 a v n.toNat)) (mx : Mesh x Lx)
    (my : Mesh y Ly) (hx : x.size < 2 ^ 32) (hy : y.size < 2 ^ 32)
    (h : (interiorBound R n x y).1 = true) :
    Finite (interiorBound R n x y).2.toBits ∧ 0 ≤ value (interiorBound R n x y).2.toBits ∧
      ∀ s ∈ Icc 0 (value Lx.toBits), ∀ t ∈ Icc 0 (value Ly.toBits),
        |-laplacian (poly2 v n.toNat) s t - poly2 a n.toNat s t| ≤
          value (interiorBound R n x y).2.toBits := by
  rw [interiorBound_eq] at h ⊢
  obtain ⟨-, fm, le0, hk⟩ := maxLoop (ok := fun k => decide ((0.0 : Float) ≤ boxSlope R n x y k))
    (w := boxSlope R n x y) (fun k hk => (slope_bound (of_decide_eq_true hk)).1)
    (fun _ => zero_lit_value.1) h
  dsimp only at le0
  rw [zero_lit_value.2] at le0
  refine ⟨fm, le0, fun s hs t ht => ?_⟩
  obtain ⟨i, hi, si1, si2⟩ := mesh_cover mx hs
  obtain ⟨j, hj, tj1, tj2⟩ := mesh_cover my ht
  have hcx := mesh_toNat (x := x) (by omega) mx.1
  have hcy := mesh_toNat (x := y) (by omega) my.1
  have hprod : (x.size - 1) * (y.size - 1) < 2 ^ 64 := by
    have h1 : (x.size - 1) * (y.size - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by norm_num
    omega
  have hcc : ((x.size.toUInt64 - 1) * (y.size.toUInt64 - 1)).toNat =
      (x.size - 1) * (y.size - 1) := by
    rw [UInt64.toNat_mul, hcx, hcy, Nat.mod_eq_of_lt hprod]
  have hk' : i * (y.size - 1) + j < (x.size - 1) * (y.size - 1) := by
    have : (i + 1) * (y.size - 1) ≤ (x.size - 1) * (y.size - 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨hok, hle⟩ := hk _ (by rw [hcc]; exact hk')
  have hpos : 0 < y.size - 1 := by omega
  have e0 : (UInt64.ofNat (i * (y.size - 1) + j)).toNat = i * (y.size - 1) + j := idx (by omega)
  have hd : (UInt64.ofNat (i * (y.size - 1) + j) / (y.size.toUInt64 - 1)).toNat = i := by
    rw [UInt64.toNat_div, e0, hcy, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hj, zero_add]
  have hm : (UInt64.ofNat (i * (y.size - 1) + j) % (y.size.toUInt64 - 1)).toNat = j := by
    rw [UInt64.toNat_mod, e0, hcy, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hd1 : (UInt64.ofNat (i * (y.size - 1) + j) / (y.size.toUInt64 - 1) + 1).toNat = i + 1 := by
    rw [UInt64.toNat_add, hd]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
  have hm1 : (UInt64.ofNat (i * (y.size - 1) + j) % (y.size.toUInt64 - 1) + 1).toNat = j + 1 := by
    rw [UInt64.toNat_add, hm]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
  unfold boxSlope at hok hle
  rw [hd, hm, hd1, hm1] at hok hle
  have hE := horner2_encloses R hn hR (make_encloses si1 si2) (make_encloses tj1 tj2)
  rw [← residual2_eq] at hE
  exact ((slope_bound (of_decide_eq_true hok)).2.2 _ hE).trans hle

/-! ### The edges -/

/-- The slope bounds of `v - g` on cell `j` of `y` at `x = 0` and `x = Lx`. -/
def ySlope (D : Array Interval) (n : UInt64) (y : Array Float) (X : Float) (j : UInt64) : Float :=
  slope (horner2T D n (point X) (make y[j.toNat]! y[(j + 1).toNat]!))

/-- The slope bounds of `v - g` on cell `i` of `x` at `y = 0` and `y = Ly`. -/
def xSlope (D : Array Interval) (n : UInt64) (x : Array Float) (Y : Float) (i : UInt64) : Float :=
  slope (horner2 D n (make x[i.toNat]! x[(i + 1).toNat]!) (point Y))

theorem edgeBound_eq (D : Array Interval) (n : UInt64) (x y : Array Float) (Lx Ly : Float) :
    edgeBound D n x y Lx Ly =
      LeanExe.loop (x.size.toUInt64 - 1)
        (LeanExe.loop (y.size.toUInt64 - 1) (true, 0.0) fun j acc =>
          (acc.1 && (decide ((0.0 : Float) ≤ ySlope D n y 0.0 j) &&
            decide ((0.0 : Float) ≤ ySlope D n y Lx j)),
            fmax acc.2 (fmax (ySlope D n y 0.0 j) (ySlope D n y Lx j))))
        fun i acc =>
          (acc.1 && (decide ((0.0 : Float) ≤ xSlope D n x 0.0 i) &&
            decide ((0.0 : Float) ≤ xSlope D n x Ly i)),
            fmax acc.2 (fmax (xSlope D n x 0.0 i) (xSlope D n x Ly i))) :=
  rfl

/-- **The boundary difference on the four edges.**  When `edgeBound` sets its flag, its word is
finite and nonnegative and bounds `|v - g|` at every boundary point of `[0, Lx] × [0, Ly]`. -/
theorem edge_bound {D : Array Interval} {v g x y : Array Float} {n : UInt64} {Lx Ly : Float}
    (hn : n.toNat ≤ 2 ^ 16)
    (hD : Encloses2 D n.toNat (fun i j => cf2 v n.toNat i j - cf2 g n.toNat i j))
    (fLx : Finite Lx.toBits) (fLy : Finite Ly.toBits) (mx : Mesh x Lx) (my : Mesh y Ly)
    (hx : x.size < 2 ^ 63) (hy : y.size < 2 ^ 63) (h : (edgeBound D n x y Lx Ly).1 = true) :
    Finite (edgeBound D n x y Lx Ly).2.toBits ∧ 0 ≤ value (edgeBound D n x y Lx Ly).2.toBits ∧
      ∀ s ∈ Icc 0 (value Lx.toBits), ∀ t ∈ Icc 0 (value Ly.toBits),
        OnBoundary (value Lx.toBits) (value Ly.toBits) s t →
          |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤
            value (edgeBound D n x y Lx Ly).2.toBits := by
  rw [edgeBound_eq] at h ⊢
  have inner := fun h1 => maxLoop (n := y.size.toUInt64 - 1) (p := (true, 0.0))
    (ok := fun j => decide ((0.0 : Float) ≤ ySlope D n y 0.0 j) &&
      decide ((0.0 : Float) ≤ ySlope D n y Lx j))
    (w := fun j => fmax (ySlope D n y 0.0 j) (ySlope D n y Lx j))
    (fun k hk => (pair_bound hk).1) (fun _ => zero_lit_value.1) h1
  obtain ⟨hp1, fo, lio, ho⟩ := maxLoop
    (ok := fun i => decide ((0.0 : Float) ≤ xSlope D n x 0.0 i) &&
      decide ((0.0 : Float) ≤ xSlope D n x Ly i))
    (w := fun i => fmax (xSlope D n x 0.0 i) (xSlope D n x Ly i))
    (fun k hk => (pair_bound hk).1) (fun h1 => (inner h1).2.1) h
  obtain ⟨-, -, l0i, hi⟩ := inner hp1
  dsimp only at l0i
  rw [zero_lit_value.2] at l0i
  refine ⟨fo, l0i.trans lio, fun s hs t ht hb => ?_⟩
  have hcx := mesh_toNat hx mx.1
  have hcy := mesh_toNat hy my.1
  have e0 : Encloses (point (0.0 : Float)) 0 := by
    have := encloses_point (0.0 : Float); rwa [zero_lit_value.2] at this
  have diff : ∀ s t, poly2 v n.toNat s t - poly2 g n.toNat s t =
      ∑ i ∈ Finset.range n.toNat, ∑ j ∈ Finset.range n.toNat,
        (cf2 v n.toNat i j - cf2 g n.toNat i j) * s ^ i * t ^ j := diff2_eq v g n.toNat
  -- A point of an edge `x = X` lies in a cell of `y`.
  have yEdge : ∀ X : Float, (X = 0.0 ∨ X = Lx) → s = value X.toBits →
      |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤
        value (LeanExe.loop (x.size.toUInt64 - 1)
          (LeanExe.loop (y.size.toUInt64 - 1) (true, 0.0) fun j acc =>
            (acc.1 && (decide ((0.0 : Float) ≤ ySlope D n y 0.0 j) &&
              decide ((0.0 : Float) ≤ ySlope D n y Lx j)),
              fmax acc.2 (fmax (ySlope D n y 0.0 j) (ySlope D n y Lx j))))
          fun i acc =>
            (acc.1 && (decide ((0.0 : Float) ≤ xSlope D n x 0.0 i) &&
              decide ((0.0 : Float) ≤ xSlope D n x Ly i)),
              fmax acc.2 (fmax (xSlope D n x 0.0 i) (xSlope D n x Ly i)))).2.toBits := by
    intro X hX hsX
    obtain ⟨j, hj, tj1, tj2⟩ := mesh_cover my ht
    obtain ⟨hok, hle⟩ := hi j (by rw [hcy]; exact hj)
    obtain ⟨-, p0, p1, l0, l1⟩ := pair_bound hok
    have hE := horner2T_encloses D hn hD (encloses_point X) (make_encloses tj1 tj2)
    rw [← diff, ← hsX] at hE
    have key : ∀ w : Float, (0.0 : Float) ≤ ySlope D n y X (UInt64.ofNat j) →
        value (ySlope D n y X (UInt64.ofNat j)).toBits ≤ value w.toBits →
          |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤ value w.toBits := by
      intro w hw hlw
      unfold ySlope at hw hlw
      rw [idx (by omega), idx1 (by omega)] at hw hlw
      exact ((slope_bound hw).2.2 _ hE).trans hlw
    rcases hX with rfl | rfl
    · exact key _ p0 ((l0.trans hle).trans lio)
    · exact key _ p1 ((l1.trans hle).trans lio)
  -- A point of an edge `y = Y` lies in a cell of `x`.
  have xEdge : ∀ Y : Float, (Y = 0.0 ∨ Y = Ly) → t = value Y.toBits →
      |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤
        value (LeanExe.loop (x.size.toUInt64 - 1)
          (LeanExe.loop (y.size.toUInt64 - 1) (true, 0.0) fun j acc =>
            (acc.1 && (decide ((0.0 : Float) ≤ ySlope D n y 0.0 j) &&
              decide ((0.0 : Float) ≤ ySlope D n y Lx j)),
              fmax acc.2 (fmax (ySlope D n y 0.0 j) (ySlope D n y Lx j))))
          fun i acc =>
            (acc.1 && (decide ((0.0 : Float) ≤ xSlope D n x 0.0 i) &&
              decide ((0.0 : Float) ≤ xSlope D n x Ly i)),
              fmax acc.2 (fmax (xSlope D n x 0.0 i) (xSlope D n x Ly i)))).2.toBits := by
    intro Y hY htY
    obtain ⟨i, hi', si1, si2⟩ := mesh_cover mx hs
    obtain ⟨hok, hle⟩ := ho i (by rw [hcx]; exact hi')
    obtain ⟨-, p0, p1, l0, l1⟩ := pair_bound hok
    have hE := horner2_encloses D hn hD (make_encloses si1 si2) (encloses_point Y)
    rw [← diff, ← htY] at hE
    have key : ∀ w : Float, (0.0 : Float) ≤ xSlope D n x Y (UInt64.ofNat i) →
        value (xSlope D n x Y (UInt64.ofNat i)).toBits ≤ value w.toBits →
          |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤ value w.toBits := by
      intro w hw hlw
      unfold xSlope at hw hlw
      rw [idx (by omega), idx1 (by omega)] at hw hlw
      exact ((slope_bound hw).2.2 _ hE).trans hlw
    rcases hY with rfl | rfl
    · exact key _ p0 (l0.trans hle)
    · exact key _ p1 (l1.trans hle)
  rcases hb with h0 | h0 | h0 | h0
  · exact yEdge 0.0 (Or.inl rfl) (by rw [zero_lit_value.2]; exact h0)
  · exact yEdge Lx (Or.inr rfl) h0
  · exact xEdge 0.0 (Or.inl rfl) (by rw [zero_lit_value.2]; exact h0)
  · exact xEdge Ly (Or.inr rfl) h0

/-! ### The input check -/

theorem positive_iff {L : Float} (fL : Finite L.toBits) :
    (0.0 : Float) < L ↔ 0 < value L.toBits := by
  have := lt_iff_value zero_lit_value.1 fL
  rwa [zero_lit_value.2] at this

/-- The program's input check is `Valid2`. -/
theorem inputOk2_iff {a v g x y : Array Float} {n : UInt64} {Lx Ly tol : Float}
    (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63) (hg : g.size < 2 ^ 63) (hx : x.size < 2 ^ 63)
    (hy : y.size < 2 ^ 63) :
    inputOk2 a v g x y n Lx Ly tol = true ↔ Valid2 a v g x y n Lx Ly tol := by
  have nb : n ≤ 65536 ↔ n.toNat ≤ 2 ^ 16 := by rw [UInt64.le_iff_toNat_le]; rfl
  have sz : ∀ c : Array Float, c.size < 2 ^ 63 → n.toNat ≤ 2 ^ 16 →
      (c.size.toUInt64 = n * n ↔ c.size = n.toNat * n.toNat) := by
    intro c hc hn
    have : n.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hn hn
    rw [← UInt64.toNat_inj, size_word hc, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  unfold inputOk2 Valid2 Mesh
  simp only [Bool.and_eq_true]
  simp only [finite_iff, coeffsOk_iff ha, coeffsOk_iff hv, coeffsOk_iff hg]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fLx, pLx⟩, fLy⟩, pLy⟩, ft⟩, hn⟩, sa⟩, sv⟩, sg⟩, ca⟩, cv⟩, cg⟩, mx⟩, my⟩
    have hn' := nb.mp hn
    exact ⟨fLx, (positive_iff fLx).mp pLx, fLy, (positive_iff fLy).mp pLy, ft, hn',
      (sz a ha hn').mp sa, (sz v hv hn').mp sv, (sz g hg hn').mp sg, ca, cv, cg,
      (meshOk_iff hx fLx).mp mx, (meshOk_iff hy fLy).mp my⟩
  · rintro ⟨fLx, pLx, fLy, pLy, ft, hn, sa, sv, sg, ca, cv, cg, mx, my⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fLx, (positive_iff fLx).mpr pLx⟩, fLy⟩, (positive_iff fLy).mpr pLy⟩, ft⟩,
      nb.mpr hn⟩, (sz a ha hn).mpr sa⟩, (sz v hv hn).mpr sv⟩, (sz g hg hn).mpr sg⟩, ca⟩, cv⟩, cg⟩,
      (meshOk_iff hx fLx).mpr mx⟩, (meshOk_iff hy fLy).mpr my⟩

/-! ### The checker -/

/-! ### Acceptance -/

/-- The nodes of a mesh of `[0, L]` lie in `[0, L]`. -/
theorem mesh_range {x : Array Float} {L : Float} (m : Mesh x L) :
    ∀ j < x.size, 0 ≤ val x j ∧ val x j ≤ value L.toBits := by
  obtain ⟨-, -, mono, x0, xL⟩ := m
  have up : ∀ i j, i ≤ j → j < x.size → val x i ≤ val x j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih => exact fun hj => (ih (by omega)).trans (mono j hj)
  intro j hj
  exact ⟨x0 ▸ up 0 j (Nat.zero_le _) hj, xL ▸ up j (x.size - 1) (by omega) (by omega)⟩

/-- The interval of a cell of a mesh of `[0, L]` is bounded by `L`. -/
theorem cell_bounded {x : Array Float} {L : Float} (m : Mesh x L) {i : ℕ} (hi : i + 1 < x.size) :
    Bounded (make x[i]! x[i + 1]!) (value L.toBits) := by
  obtain ⟨r0, r1⟩ := mesh_range m i (by omega)
  obtain ⟨s0, s1⟩ := mesh_range m (i + 1) hi
  exact make_bounded (m.2.1 i (by omega)) (m.2.1 (i + 1) hi) (m.2.2.1 i hi)
    ((abs_of_nonneg r0).le.trans r1) ((abs_of_nonneg s0).le.trans s1)

/-- A bounded interval that encloses some value has a nonnegative finite slope bound at most its
bound. -/
theorem slope_le {d : Interval} {B y : ℝ} (hb : Bounded d B) (he : Encloses d y) :
    (0.0 : Float) ≤ slope d ∧ Finite (slope d).toBits ∧ value (slope d).toBits ≤ B := by
  obtain ⟨hs, fl, fh, bl, bh⟩ := hb
  obtain ⟨-, -, -, c1, c2⟩ := he hs
  have hPr : Library.Numerics.Interval.Cells.Proper d := ⟨hs, fl, fh, c1.trans c2⟩
  obtain ⟨fsl, vsl, -⟩ := (Library.Numerics.Interval.Cells.slope_sound d).1 hPr
  have hv0 : 0 ≤ value (slope d).toBits := by
    rw [vsl]
    have := c1.trans c2
    rcases le_total 0 (value d.hi.toBits) with h | h
    · exact le_max_of_le_right h
    · exact le_max_of_le_left (by linarith)
  refine ⟨(Library.Numerics.Interval.Cells.zero_le_iff fsl).mpr hv0, fsl, ?_⟩
  rw [vsl]
  exact max_le (by linarith [(abs_le.mp bl).1]) (abs_le.mp bh).2

/-- Two slope bounds that `slope_le` gives: the test of the edge loops passes, and their larger is
finite and at most the same bound. -/
theorem pair_accepts {d0 d1 : Interval} {M : ℝ}
    (h0 : (0.0 : Float) ≤ slope d0 ∧ Finite (slope d0).toBits ∧ value (slope d0).toBits ≤ M)
    (h1 : (0.0 : Float) ≤ slope d1 ∧ Finite (slope d1).toBits ∧ value (slope d1).toBits ≤ M) :
    (decide ((0.0 : Float) ≤ slope d0) && decide ((0.0 : Float) ≤ slope d1)) = true ∧
      Finite (fmax (slope d0) (slope d1)).toBits ∧
      value (fmax (slope d0) (slope d1)).toBits ≤ M := by
  obtain ⟨fm, vm⟩ := fmax_value h0.2.1 h1.2.1
  refine ⟨by simp [h0.1, h1.1], fm, ?_⟩
  rw [vm]
  exact max_le h0.2.2 h1.2.2

/-- A loop of the form of `maxLoop` whose every step passes its test with a finite word at most `M`,
from a set flag and a finite word at most `M`, ends with its flag set and a finite word at most
`M`. -/
theorem maxLoop_accepts {n : UInt64} {p : Bool × Float} {ok : UInt64 → Bool} {w : UInt64 → Float}
    {M : ℝ} (hw : ∀ k < n.toNat, ok (UInt64.ofNat k) = true ∧ Finite (w (UInt64.ofNat k)).toBits ∧
      value (w (UInt64.ofNat k)).toBits ≤ M)
    (hp : p.1 = true) (fp : Finite p.2.toBits) (vp : value p.2.toBits ≤ M) :
    (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).1 = true ∧
      Finite (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).2.toBits ∧
      value (LeanExe.loop n p fun k acc => (acc.1 && ok k, fmax acc.2 (w k))).2.toBits ≤ M :=
  loop_induction (n := n) (init := p) (f := fun k acc => (acc.1 && ok k, fmax acc.2 (w k)))
    (fun _ acc => acc.1 = true ∧ Finite acc.2.toBits ∧ value acc.2.toBits ≤ M) ⟨hp, fp, vp⟩
    (fun j acc hj ih => by
      obtain ⟨h1, fa, va⟩ := ih
      obtain ⟨hok, fw, vw⟩ := hw j hj
      obtain ⟨fm, vm⟩ := fmax_value fa fw
      dsimp only
      refine ⟨by simp [h1, hok], fm, ?_⟩
      rw [vm]
      exact max_le va vw)

/-- **The boxes accept.**  When the residual's coefficient intervals are bounded by `rcBound` and
`residualMagnitude2` at `max(1, Lx)` and `max(1, Ly)` is at most `2^898`, `interiorBound` sets its
flag, and its word is finite and at most that magnitude. -/
theorem interior_accepts {R : Array Interval} {a v x y : Array Float} {n : UInt64} {Lx Ly : Float}
    (hn : n.toNat ≤ 2 ^ 16) (hR : Encloses2 R n.toNat (rc2 a v n.toNat))
    (hRB : ∀ i < n.toNat, ∀ j < n.toNat, Bounded R[i * n.toNat + j]! (rcBound a v n.toNat i j))
    (mx : Mesh x Lx) (my : Mesh y Ly) (hx : x.size < 2 ^ 32) (hy : y.size < 2 ^ 32)
    (hM : residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ≤
      2 ^ 898) :
    (interiorBound R n x y).1 = true ∧ Finite (interiorBound R n x y).2.toBits ∧
      value (interiorBound R n x y).2.toBits ≤
        residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) := by
  have hM0 : 0 ≤ residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits))
      (max 1 (value Ly.toBits)) :=
    boxBound_nonneg (rcBound_nonneg a v n.toNat) _ (zero_le_one.trans (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _))
  have hcx := mesh_toNat (x := x) (by omega) mx.1
  have hcy := mesh_toNat (x := y) (by omega) my.1
  have hprod : (x.size - 1) * (y.size - 1) < 2 ^ 64 := by
    have h1 : (x.size - 1) * (y.size - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by norm_num
    omega
  have hcc : ((x.size.toUInt64 - 1) * (y.size.toUInt64 - 1)).toNat =
      (x.size - 1) * (y.size - 1) := by
    rw [UInt64.toNat_mul, hcx, hcy, Nat.mod_eq_of_lt hprod]
  have hbox : ∀ k < ((x.size.toUInt64 - 1) * (y.size.toUInt64 - 1)).toNat,
      decide ((0.0 : Float) ≤ boxSlope R n x y (UInt64.ofNat k)) = true ∧
        Finite (boxSlope R n x y (UInt64.ofNat k)).toBits ∧
        value (boxSlope R n x y (UInt64.ofNat k)).toBits ≤
          residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) := by
    intro k hk
    rw [hcc] at hk
    have hpos : 0 < y.size - 1 := by have := my.1; omega
    have hi : k / (y.size - 1) < x.size - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)
    have hj : k % (y.size - 1) < y.size - 1 := Nat.mod_lt _ hpos
    have e0 : (UInt64.ofNat k).toNat = k := idx (by omega)
    have hd : (UInt64.ofNat k / (y.size.toUInt64 - 1)).toNat = k / (y.size - 1) := by
      rw [UInt64.toNat_div, e0, hcy]
    have hm : (UInt64.ofNat k % (y.size.toUInt64 - 1)).toNat = k % (y.size - 1) := by
      rw [UInt64.toNat_mod, e0, hcy]
    have hd1 : (UInt64.ofNat k / (y.size.toUInt64 - 1) + 1).toNat = k / (y.size - 1) + 1 := by
      rw [UInt64.toNat_add, hd]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
    have hm1 : (UInt64.ofNat k % (y.size.toUInt64 - 1) + 1).toNat = k % (y.size - 1) + 1 := by
      rw [UInt64.toNat_add, hm]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
    have hb := horner2_bounded R hn (cell_bounded mx (i := k / (y.size - 1)) (by omega))
      (cell_bounded my (i := k % (y.size - 1)) (by omega)) (rcBound_nonneg a v n.toNat) hRB hM
    have he := horner2_encloses R hn hR
      (make_encloses le_rfl (mx.2.2.1 (k / (y.size - 1)) (by omega)))
      (make_encloses le_rfl (my.2.2.1 (k % (y.size - 1)) (by omega)))
    obtain ⟨s0, sf, sv⟩ := slope_le hb he
    unfold boxSlope
    rw [hd, hm, hd1, hm1]
    exact ⟨decide_eq_true s0, sf, sv⟩
  rw [interiorBound_eq]
  exact maxLoop_accepts
    (ok := fun k => decide ((0.0 : Float) ≤ boxSlope R n x y k)) (w := boxSlope R n x y)
    (p := (true, 0.0)) hbox rfl zero_lit_value.1 (by rw [zero_lit_value.2]; exact hM0)

/-- **The edges accept.**  When the coefficient intervals of `v - g` are bounded by `dcBound` and
`boundaryMagnitude2` at `max(1, Lx)` and `max(1, Ly)` is at most `2^898`, `edgeBound` sets its
flag, and its word is finite and at most that magnitude. -/
theorem edge_accepts {D : Array Interval} {v g x y : Array Float} {n : UInt64} {Lx Ly : Float}
    (hn : n.toNat ≤ 2 ^ 16)
    (hD : Encloses2 D n.toNat (fun i j => cf2 v n.toNat i j - cf2 g n.toNat i j))
    (hDB : ∀ i < n.toNat, ∀ j < n.toNat, Bounded D[i * n.toNat + j]! (dcBound v g n.toNat i j))
    (fLx : Finite Lx.toBits) (pLx : 0 < value Lx.toBits) (fLy : Finite Ly.toBits)
    (pLy : 0 < value Ly.toBits) (mx : Mesh x Lx) (my : Mesh y Ly) (hx : x.size < 2 ^ 63)
    (hy : y.size < 2 ^ 63)
    (hM : boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ≤
      2 ^ 898) :
    (edgeBound D n x y Lx Ly).1 = true ∧ Finite (edgeBound D n x y Lx Ly).2.toBits ∧
      value (edgeBound D n x y Lx Ly).2.toBits ≤
        boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) := by
  set M := boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits))
    with hMdef
  have hM0 : 0 ≤ M :=
    boxBound_nonneg (dcBound_nonneg v g n.toNat) _ (zero_le_one.trans (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _))
  have hcx := mesh_toNat hx mx.1
  have hcy := mesh_toNat hy my.1
  have e0 : Encloses (point (0.0 : Float)) 0 := by
    have := encloses_point (0.0 : Float); rwa [zero_lit_value.2] at this
  have b0x : Bounded (point (0.0 : Float)) (value Lx.toBits) := zero_bounded.mono pLx.le
  have b0y : Bounded (point (0.0 : Float)) (value Ly.toBits) := zero_bounded.mono pLy.le
  have bLx : Bounded (point Lx) (value Lx.toBits) := by
    have := point_bounded fLx; rwa [abs_of_pos pLx] at this
  have bLy : Bounded (point Ly) (value Ly.toBits) := by
    have := point_bounded fLy; rwa [abs_of_pos pLy] at this
  -- The cells of `y` at `x = 0` and `x = Lx`.
  have ycell : ∀ (X : Float), Bounded (point X) (value Lx.toBits) → ∀ j < y.size - 1,
      (0.0 : Float) ≤ ySlope D n y X (UInt64.ofNat j) ∧
        Finite (ySlope D n y X (UInt64.ofNat j)).toBits ∧
        value (ySlope D n y X (UInt64.ofNat j)).toBits ≤ M := by
    intro X hX j hj
    unfold ySlope
    rw [idx (by omega), idx1 (by omega)]
    exact slope_le (horner2T_bounded D hn hX (cell_bounded my (i := j) (by omega))
      (dcBound_nonneg v g n.toNat) hDB hM)
      (horner2T_encloses D hn hD (encloses_point X) (make_encloses le_rfl (my.2.2.1 j (by omega))))
  -- The cells of `x` at `y = 0` and `y = Ly`.
  have xcell : ∀ (Y : Float), Bounded (point Y) (value Ly.toBits) → ∀ i < x.size - 1,
      (0.0 : Float) ≤ xSlope D n x Y (UInt64.ofNat i) ∧
        Finite (xSlope D n x Y (UInt64.ofNat i)).toBits ∧
        value (xSlope D n x Y (UInt64.ofNat i)).toBits ≤ M := by
    intro Y hY i hi
    unfold xSlope
    rw [idx (by omega), idx1 (by omega)]
    exact slope_le (horner2_bounded D hn (cell_bounded mx (i := i) (by omega)) hY
      (dcBound_nonneg v g n.toNat) hDB hM)
      (horner2_encloses D hn hD (make_encloses le_rfl (mx.2.2.1 i (by omega))) (encloses_point Y))
  rw [edgeBound_eq]
  obtain ⟨i1, if1, iv1⟩ := maxLoop_accepts (n := y.size.toUInt64 - 1) (p := (true, 0.0))
    (ok := fun j => decide ((0.0 : Float) ≤ ySlope D n y 0.0 j) &&
      decide ((0.0 : Float) ≤ ySlope D n y Lx j))
    (w := fun j => fmax (ySlope D n y 0.0 j) (ySlope D n y Lx j)) (M := M)
    (fun j hj => by
      rw [hcy] at hj
      exact pair_accepts (ycell 0.0 b0x j hj) (ycell Lx bLx j hj))
    rfl zero_lit_value.1 (by rw [zero_lit_value.2]; exact hM0)
  exact maxLoop_accepts (n := x.size.toUInt64 - 1)
    (ok := fun i => decide ((0.0 : Float) ≤ xSlope D n x 0.0 i) &&
      decide ((0.0 : Float) ≤ xSlope D n x Ly i))
    (w := fun i => fmax (xSlope D n x 0.0 i) (xSlope D n x Ly i)) (M := M)
    (fun i hi => by
      rw [hcx] at hi
      exact pair_accepts (xcell 0.0 b0y i hi) (xcell Ly bLy i hi))
    i1 if1 iv1

/-- A report of status 3 meets the relation for valid input outside `ModerateInput2`. -/
theorem spec2_three {a v g x y : Array Float} {n : UInt64} {Lx Ly tol : Float}
    (hV : Valid2 a v g x y n Lx Ly tol) (hnm : ¬ModerateInput2 a v g n Lx Ly) :
    CheckSpec2 a v g x y n Lx Ly tol ⟨3, 0.0, 0.0, 0.0⟩ :=
  ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
    fun h => by rcases h with h | h <;> exact absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ hm => absurd hm hnm,
    fun _ hm => absurd hm hnm⟩

/-- **The checker against its relation.**  For coefficient arrays of fewer than `2^63` elements and
meshes of fewer than `2^32` nodes, the report of `poissonCheck2` meets `CheckSpec2`. -/
theorem poissonCheck2_sound {a v g x y : Array Float} {n : UInt64} {Lx Ly tol : Float}
    (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63) (hg : g.size < 2 ^ 63) (hx : x.size < 2 ^ 32)
    (hy : y.size < 2 ^ 32) :
    CheckSpec2 a v g x y n Lx Ly tol (poissonCheck2 a v g x y n Lx Ly tol) := by
  have hvi := inputOk2_iff (n := n) (Lx := Lx) (Ly := Ly) (tol := tol) ha hv hg
    (x := x) (y := y) (by omega) (by omega)
  by_cases hin : inputOk2 a v g x y n Lx Ly tol = true
  · have hV := hvi.mp hin
    have hV' := hV
    obtain ⟨fLx, pLx, fLy, pLy, ft, hn, sa, sv, sg, fa, fv, fg, mx, my⟩ := hV'
    have pos : ∀ k : UInt64, k.toNat < n.toNat * n.toNat → 0 < n.toNat := fun k hk => by
      rcases Nat.eq_zero_or_pos n.toNat with h | h
      · rw [h] at hk; omega
      · exact h
    have hR : Encloses2 (LeanExe.build (n * n) fun k => resCoeff2 a v n k) n.toNat
        (rc2 a v n.toNat) :=
      build_encloses2 hn fun k hk => resCoeff2_encloses hn (pos k hk) hk sa fa sv fv
    have hD : Encloses2 (LeanExe.build (n * n) fun k => diffCoeff2 v g n k) n.toNat
        (fun i j => cf2 v n.toNat i j - cf2 g n.toNat i j) :=
      build_encloses2 hn fun k hk => diffCoeff2_encloses hn (pos k hk) hk sv fv sg fg
    have hw1 : (1 : ℝ) ≤ max 1 (value Lx.toBits) := le_max_left _ _
    have hw2 : (1 : ℝ) ≤ max 1 (value Ly.toBits) := le_max_left _ _
    -- Under `ModerateInput2`, the coefficient intervals are bounded.
    have hRB : ModerateInput2 a v g n Lx Ly → ∀ i < n.toNat, ∀ j < n.toNat,
        Bounded (LeanExe.build (n * n) fun k => resCoeff2 a v n k)[i * n.toNat + j]!
          (rcBound a v n.toNat i j) := fun hm =>
      build_at2 (P := fun I i j => Bounded I (rcBound a v n.toNat i j)) hn fun k hk =>
        resCoeff2_bounded hn (pos k hk) hk sa fa sv fv
          (((le_boxBound (rcBound_nonneg a v n.toNat) hw1 hw2 (Nat.div_lt_of_lt_mul hk)
            (Nat.mod_lt _ (pos k hk))).trans hm.2.1).trans (by norm_num))
    have hDB : ModerateInput2 a v g n Lx Ly → ∀ i < n.toNat, ∀ j < n.toNat,
        Bounded (LeanExe.build (n * n) fun k => diffCoeff2 v g n k)[i * n.toNat + j]!
          (dcBound v g n.toNat i j) := fun hm =>
      build_at2 (P := fun I i j => Bounded I (dcBound v g n.toNat i j)) hn fun k hk =>
        diffCoeff2_bounded hn (pos k hk) hk sv fv sg fg
          (((le_boxBound (dcBound_nonneg v g n.toNat) hw1 hw2 (Nat.div_lt_of_lt_mul hk)
            (Nat.mod_lt _ (pos k hk))).trans hm.2.2).trans (by norm_num))
    unfold poissonCheck2
    rw [ite_eq_left hin]
    dsimp only
    set R := LeanExe.build (n * n) fun k => resCoeff2 a v n k
    set D := LeanExe.build (n * n) fun k => diffCoeff2 v g n k
    -- Under `ModerateInput2`, both loops set their flags, with words within the magnitudes.
    have hacc : ModerateInput2 a v g n Lx Ly →
        ((interiorBound R n x y).1 = true ∧ Finite (interiorBound R n x y).2.toBits ∧
          value (interiorBound R n x y).2.toBits ≤
            residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits))) ∧
        ((edgeBound D n x y Lx Ly).1 = true ∧ Finite (edgeBound D n x y Lx Ly).2.toBits ∧
          value (edgeBound D n x y Lx Ly).2.toBits ≤
            boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits))) :=
      fun hm => ⟨interior_accepts hn hR (hRB hm) mx my hx hy (hm.2.1.trans (by norm_num)),
        edge_accepts hn hD (hDB hm) fLx pLx fLy pLy mx my (by omega) (by omega)
          (hm.2.2.trans (by norm_num))⟩
    by_cases hok : ((interiorBound R n x y).1 && (edgeBound D n x y Lx Ly).1) = true
    · rw [ite_eq_left hok]
      simp only [Bool.and_eq_true] at hok
      obtain ⟨fe, he0, hres⟩ := interior_bound (a := a) (v := v) hn hR mx my hx hy hok.1
      obtain ⟨fd, hd0, hbd⟩ := edge_bound hn hD fLx fLy mx my (by omega) (by omega) hok.2
      obtain ⟨fL, vL⟩ := fmin_value fLx fLy
      have hl : 0 ≤ value (fmin Lx Ly).toBits := by rw [vL]; exact (lt_min pLx pLy).le
      have stab : ∀ b : Float, value (edgeBound D n x y Lx Ly).2.toBits +
          min (value Lx.toBits) (value Ly.toBits) ^ 2 / 8 *
            value (interiorBound R n x y).2.toBits ≤ value b.toBits →
          ∀ u, Solves2 (value Lx.toBits) (value Ly.toBits) (poly2 a n.toNat) (poly2 g n.toNat) u →
            ∀ s ∈ Icc 0 (value Lx.toBits), ∀ t ∈ Icc 0 (value Ly.toBits),
              |poly2 v n.toNat s t - u s t| ≤ value b.toBits :=
        fun b hb u hu s hs t ht =>
          (poisson2_stability hu (poly2_regular v n.toNat _ _)
            (fun s hs t ht => hres s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) hbd
            s hs t ht).trans hb
      unfold finish
      dsimp only
      split_ifs with hfin ht
      · obtain ⟨fb, lo, hi⟩ := finish_bounds hl he0 hd0 hfin
        rw [vL] at lo hi
        exact ⟨Or.inl rfl, ⟨fun h => absurd (show (0 : UInt64) = 1 from h) (by decide),
          fun h => absurd hV h⟩,
          fun _ => ⟨fb, fe, fd, hres, hbd, lo, hi, stab _ lo⟩,
          fun _ => (le_iff_value fb ft).mp ht,
          fun h => absurd (show (0 : UInt64) = 2 from h) (by decide), fun _ _ => Or.inl rfl,
          fun _ hm => ⟨(hacc hm).1.2.2, (hacc hm).2.2.2⟩⟩
      · obtain ⟨fb, lo, hi⟩ := finish_bounds hl he0 hd0 hfin
        rw [vL] at lo hi
        exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          ⟨fun h => absurd (show (2 : UInt64) = 1 from h) (by decide), fun h => absurd hV h⟩,
          fun _ => ⟨fb, fe, fd, hres, hbd, lo, hi, stab _ lo⟩,
          fun h => absurd (show (2 : UInt64) = 0 from h) (by decide),
          fun _ => lt_of_not_ge fun h => ht ((le_iff_value fb ft).mpr h), fun _ _ => Or.inr rfl,
          fun _ hm => ⟨(hacc hm).1.2.2, (hacc hm).2.2.2⟩⟩
      · refine spec2_three hV fun hm => hfin ?_
        obtain ⟨⟨-, -, he⟩, ⟨-, -, hd⟩⟩ := hacc hm
        exact finish_accepts fL (by rw [vL]; exact lt_min pLx pLy) (by rw [vL]; exact hm.1) fe he0
          (he.trans hm.2.1) fd hd0 (hd.trans hm.2.2)
    · rw [ite_eq_right hok]
      refine spec2_three hV fun hm => hok ?_
      obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hacc hm
      simp only [h1, h2, Bool.and_self]
  · unfold poissonCheck2
    rw [ite_eq_right hin]
    have hnv : ¬Valid2 a v g x y n Lx Ly tol := fun h => hin (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h hnv,
      fun h => absurd h hnv⟩

/-- **Acceptance.**  Valid input with `ModerateInput2` and meshes of fewer than `2^32` nodes gets
status 0 or 2: the checker computes a bound, and status 3 arises only outside those magnitudes. -/
theorem poissonCheck2_accepts {a v g x y : Array Float} {n : UInt64} {Lx Ly tol : Float}
    (hx : x.size < 2 ^ 32) (hy : y.size < 2 ^ 32) (hV : Valid2 a v g x y n Lx Ly tol)
    (hm : ModerateInput2 a v g n Lx Ly) :
    (poissonCheck2 a v g x y n Lx Ly tol).status = 0 ∨
      (poissonCheck2 a v g x y n Lx Ly tol).status = 2 := by
  obtain ⟨-, -, -, -, -, hn, sa, sv, sg, -⟩ := id hV
  have hnn : n.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hn hn
  exact (poissonCheck2_sound (by omega) (by omega) (by omega) hx hy).2.2.2.2.2.1 hV hm

/-- **The words under `ModerateInput2`.**  For valid input with `ModerateInput2` and meshes of fewer
than `2^32` nodes, the residual word is at most `residualMagnitude2` and the boundary word at most
`boundaryMagnitude2`, both at `max(1, Lx)` and `max(1, Ly)`. -/
theorem poissonCheck2_words {a v g x y : Array Float} {n : UInt64} {Lx Ly tol : Float}
    (hx : x.size < 2 ^ 32) (hy : y.size < 2 ^ 32) (hV : Valid2 a v g x y n Lx Ly tol)
    (hm : ModerateInput2 a v g n Lx Ly) :
    value (poissonCheck2 a v g x y n Lx Ly tol).residual.toBits ≤
        residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ∧
      value (poissonCheck2 a v g x y n Lx Ly tol).boundary.toBits ≤
        boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) := by
  obtain ⟨-, -, -, -, -, hn, sa, sv, sg, -⟩ := id hV
  have hnn : n.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hn hn
  exact (poissonCheck2_sound (by omega) (by omega) (by omega) hx hy).2.2.2.2.2.2 hV hm

end Library.Numerics.Poisson.Rectangle.Checker
