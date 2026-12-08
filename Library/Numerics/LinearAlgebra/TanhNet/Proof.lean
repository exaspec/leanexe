module

public import Library.Numerics.LinearAlgebra.TanhNet.Program
public import Library.Numerics.LinearAlgebra.TanhNet.Spec
public import Library.Numerics.LinearAlgebra.Inflated.Affine.Proof
public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Proof
public import Library.Numerics.Interval.Jets.TanhProof

@[expose] public section

/-!
Soundness of the networks.  `layerW_get` and `layerB_get` give the elements of the copies of layer
`l`'s weights and bias as elements of the flat arrays, so that `mat n n (layerW Ws l n)` is
`layerMat Ws n l` and `vec n (layerB bs l n)` is `layerVec bs n l`.  `tanhBox_sound` applies the
jet family's `encloses_tanhVal` to each coordinate.  Each layer of the three networks then maps
every point of an accepted box of finite ordered intervals into its result box
(`stepOutward_sound`, `stepInflated_sound`, `stepMidRad_sound`), from `intervalAffine_sound`,
`intervalAffineInflated_sound`, and `midRadMul_sound` with the interval library's `encloses_add`.
`net_loop` proves the containment for the loop over all layers by induction, and
`netOutward_sound`, `netInflated_sound`, and `netMidRad_sound` state the containment of the
network's output for every input of the box.
-/

namespace Library.Numerics.LinearAlgebra.TanhNet

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec collect collect_spec allFinite
  allFinite_iff validBox validBox_iff intervalAffine intervalAffine_sound mat)
open Library.Numerics.LinearAlgebra.Inflated.Affine (intervalAffineInflated
  intervalAffineInflated_sound)
open Library.Numerics.LinearAlgebra.Inflated.MidRad (midRadMul midRadMul_sound)
open Library.Numerics.Interval.Jets (tanhVal encloses_tanhVal)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

/-- A box of `n` finite ordered intervals. -/
def BoxOK (n : ℕ) (s : IntervalVec) : Prop :=
  s.lo.size = n ∧ s.hi.size = n ∧
    ∀ i < n, Finite s.lo[i]!.toBits ∧ Finite s.hi[i]!.toBits ∧ value s.lo[i]!.toBits ≤ value s.hi[i]!.toBits

/-! ### The layers' words -/

theorem sq_toNat {n : UInt64} (hn : n.toNat < 2 ^ 16) : (n * n).toNat = n.toNat * n.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt (by nlinarith)

theorem lnn_lt {l n e : ℕ} (hl : l < 2 ^ 32) (hn : n < 2 ^ 16) (he : e < n * n) :
    l * (n * n) + e < 2 ^ 64 := by
  have h1 : n * n ≤ 2 ^ 32 := by nlinarith
  calc l * (n * n) + e < l * (n * n) + n * n := by omega
    _ = (l + 1) * (n * n) := by ring
    _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul (by omega) h1
    _ = 2 ^ 64 := by norm_num

theorem layerW_size (Ws : Array Float) {l n : UInt64} (hn : n.toNat < 2 ^ 16) :
    (layerW Ws l n).size = n.toNat * n.toNat := by
  rw [layerW, LeanExe.Dialect.build_size, sq_toNat hn]

theorem layerB_size (bs : Array Float) (l n : UInt64) : (layerB bs l n).size = n.toNat := by
  rw [layerB, LeanExe.Dialect.build_size]

theorem layerW_get (Ws : Array Float) {l n : UInt64} (hn : n.toNat < 2 ^ 16) (hl : l.toNat < 2 ^ 32)
    {e : ℕ} (he : e < n.toNat * n.toNat) :
    (layerW Ws l n)[e]! = Ws[l.toNat * (n.toNat * n.toNat) + e]! := by
  have hb := lnn_lt hl hn he
  rw [layerW, LeanExe.Dialect.build_get (by rw [sq_toNat hn]; exact he)]
  congr 1
  rw [UInt64.toNat_add, UInt64.toNat_mul, sq_toNat hn, ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hb), Nat.mod_eq_of_lt hb]

theorem layerB_get (bs : Array Float) {l n : UInt64} (hn : n.toNat < 2 ^ 16) (hl : l.toNat < 2 ^ 32)
    {i : ℕ} (hi : i < n.toNat) : (layerB bs l n)[i]! = bs[l.toNat * n.toNat + i]! := by
  have hb : l.toNat * n.toNat + i < 2 ^ 64 := by
    calc l.toNat * n.toNat + i < (l.toNat + 1) * n.toNat := by nlinarith
      _ ≤ 2 ^ 32 * 2 ^ 16 := Nat.mul_le_mul (by omega) hn.le
      _ < 2 ^ 64 := by norm_num
  rw [layerB, LeanExe.Dialect.build_get hi]
  congr 1
  rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hb), Nat.mod_eq_of_lt hb]

theorem mat_layerW (Ws : Array Float) {l n : UInt64} (hn : n.toNat < 2 ^ 16)
    (hl : l.toNat < 2 ^ 32) : mat n.toNat n.toNat (layerW Ws l n) = layerMat Ws n.toNat l.toNat := by
  funext i j
  have he : i.val * n.toNat + j.val < n.toNat * n.toNat := by
    calc i.val * n.toNat + j.val < i.val * n.toNat + n.toNat := by omega
      _ = (i.val + 1) * n.toNat := by ring
      _ ≤ n.toNat * n.toNat := Nat.mul_le_mul_right _ i.isLt
  simp only [mat, layerMat, layerW_get Ws hn hl he]

theorem vec_layerB (bs : Array Float) {l n : UInt64} (hn : n.toNat < 2 ^ 16)
    (hl : l.toNat < 2 ^ 32) : vec n.toNat (layerB bs l n) = layerVec bs n.toNat l.toNat := by
  funext i
  simp only [vec, layerVec, layerB_get bs hn hl i.isLt]

/-- The weights of a layer of valid input are finite. -/
theorem layerW_finite {Ws bs lo hi : Array Float} {n L : ℕ} (hV : ValidNet Ws bs lo hi n L)
    {l nn : UInt64} (hn : nn.toNat = n) (hl : l.toNat < L) :
    ∀ e < (layerW Ws l nn).size, Finite (layerW Ws l nn)[e]!.toBits := fun e he => by
  subst hn
  have hn16 : nn.toNat < 2 ^ 16 := hV.1
  have hL := hV.2.1
  rw [layerW_size Ws hn16] at he
  rw [layerW_get Ws hn16 (by omega) he]
  refine hV.2.2.2.2.2.2.1 _ ?_
  calc l.toNat * (nn.toNat * nn.toNat) + e < l.toNat * (nn.toNat * nn.toNat) + nn.toNat * nn.toNat :=
        by omega
    _ = (l.toNat + 1) * (nn.toNat * nn.toNat) := by ring
    _ ≤ L * (nn.toNat * nn.toNat) := Nat.mul_le_mul_right _ hl

/-- The bias of a layer of valid input is finite. -/
theorem layerB_finite {Ws bs lo hi : Array Float} {n L : ℕ} (hV : ValidNet Ws bs lo hi n L)
    {l nn : UInt64} (hn : nn.toNat = n) (hl : l.toNat < L) :
    ∀ i < nn.toNat, Finite (layerB bs l nn)[i]!.toBits := fun i hi' => by
  subst hn
  have hn16 : nn.toNat < 2 ^ 16 := hV.1
  have hL := hV.2.1
  rw [layerB_get bs hn16 (by omega) hi']
  refine hV.2.2.2.2.2.2.2.1 _ ?_
  calc l.toNat * nn.toNat + i < l.toNat * nn.toNat + nn.toNat := by omega
    _ = (l.toNat + 1) * nn.toNat := by ring
    _ ≤ L * nn.toNat := Nat.mul_le_mul_right _ hl

/-! ### Tanh of a box -/

theorem tanhBox_status (lo hi : Array Float) (n : UInt64) :
    ((tanhBox lo hi n).status = 0 ∨ (tanhBox lo hi n).status = 1) ∧
      ((tanhBox lo hi n).status ≠ 0 → (tanhBox lo hi n).lo = #[] ∧ (tanhBox lo hi n).hi = #[]) := by
  obtain ⟨-, h01, -, hne⟩ := collect_spec (LeanExe.build n fun i =>
    tanhVal ⟨0, lo[i.toNat]!, hi[i.toNat]!⟩) n
  exact ⟨h01, hne⟩

/-- **Tanh of a box.**  An accepted `tanhBox` of finite ends holds `tanh y` for every `y` of the box,
in a box of finite ordered intervals. -/
theorem tanhBox_sound {lo hi : Array Float} {n : UInt64}
    (hf : ∀ i < n.toNat, Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits ∧
      value lo[i]!.toBits ≤ value hi[i]!.toBits)
    (h : (tanhBox lo hi n).status = 0) :
    BoxOK n.toNat (tanhBox lo hi n) ∧
      ∀ y ∈ Set.Icc (vec n.toNat lo) (vec n.toNat hi),
        (fun i => Real.tanh (y i)) ∈
          Set.Icc (vec n.toNat (tanhBox lo hi n).lo) (vec n.toNat (tanhBox lo hi n).hi) := by
  set rows := (LeanExe.build n fun i => tanhVal ⟨0, lo[i.toNat]!, hi[i.toNat]!⟩) with hrows
  have ht : tanhBox lo hi n = collect rows n := rfl
  rw [ht] at h ⊢
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec rows n
  have hall := hacc.mp h
  obtain ⟨s1, s2, hget⟩ := hshape h
  have row : ∀ i < n.toNat, rows[i]! = tanhVal ⟨0, lo[i]!, hi[i]!⟩ := fun i hi' => by
    rw [hrows, LeanExe.Dialect.build_get hi', ofNat_toNat (hi'.trans n.toNat_lt)]
  have cont : ∀ i < n.toNat, ∀ x, value lo[i]!.toBits ≤ x → x ≤ value hi[i]!.toBits →
      Contains (tanhVal ⟨0, lo[i]!, hi[i]!⟩) (Real.tanh x) := fun i hi' x h1 h2 => by
    have hc : Encloses (⟨0, lo[i]!, hi[i]!⟩ : Interval) x := fun _ =>
      ⟨rfl, (hf i hi').1, (hf i hi').2.1, h1, h2⟩
    have hs := hall i hi'
    rw [row i hi'] at hs
    exact encloses_tanhVal hc hs
  refine ⟨⟨s1, s2, fun i hi' => ?_⟩, fun y hy => ⟨fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨g1, g2⟩ := hget i hi'
    rw [row i hi'] at g1 g2
    obtain ⟨-, f1, f2, b1, b2⟩ := cont i hi' _ le_rfl (hf i hi').2.2
    exact ⟨by rw [g1]; exact f1, by rw [g2]; exact f2, by rw [g1, g2]; exact b1.trans b2⟩
  · obtain ⟨g1, -⟩ := hget i.val i.isLt
    rw [row i.val i.isLt] at g1
    obtain ⟨-, -, -, b1, -⟩ := cont i.val i.isLt (y i) (hy.1 i) (hy.2 i)
    show value (collect rows n).lo[i.val]!.toBits ≤ Real.tanh (y i)
    rw [g1]
    exact b1
  · obtain ⟨-, g2⟩ := hget i.val i.isLt
    rw [row i.val i.isLt] at g2
    obtain ⟨-, -, -, -, b2⟩ := cont i.val i.isLt (y i) (hy.1 i) (hy.2 i)
    show Real.tanh (y i) ≤ value (collect rows n).hi[i.val]!.toBits
    rw [g2]
    exact b2

/-! ### The layers -/

/-- The input of a layer: valid weights and bias of layer `l < L`, and an accepted box. -/
theorem box_lo_mem {n : ℕ} {s : IntervalVec} (hs : BoxOK n s) :
    vec n s.lo ∈ Set.Icc (vec n s.lo) (vec n s.hi) :=
  ⟨le_rfl, fun i => (hs.2.2 i.val i.isLt).2.2⟩

theorem stepOutward_status (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    ((stepOutward Ws bs n l s).status = 0 ∨ (stepOutward Ws bs n l s).status = 1) ∧
      ((stepOutward Ws bs n l s).status ≠ 0 →
        (stepOutward Ws bs n l s).lo = #[] ∧ (stepOutward Ws bs n l s).hi = #[]) := by
  unfold stepOutward
  dsimp only
  split_ifs
  · exact tanhBox_status _ _ _
  · exact ⟨Or.inr rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem stepInflated_status (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    ((stepInflated Ws bs n l s).status = 0 ∨ (stepInflated Ws bs n l s).status = 1) ∧
      ((stepInflated Ws bs n l s).status ≠ 0 →
        (stepInflated Ws bs n l s).lo = #[] ∧ (stepInflated Ws bs n l s).hi = #[]) := by
  unfold stepInflated
  dsimp only
  split_ifs
  · exact tanhBox_status _ _ _
  · exact ⟨Or.inr rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem stepMidRad_status (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    ((stepMidRad Ws bs n l s).status = 0 ∨ (stepMidRad Ws bs n l s).status = 1) ∧
      ((stepMidRad Ws bs n l s).status ≠ 0 →
        (stepMidRad Ws bs n l s).lo = #[] ∧ (stepMidRad Ws bs n l s).hi = #[]) := by
  unfold stepMidRad
  dsimp only
  split_ifs
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (LeanExe.build n fun i =>
      tanhVal (add ⟨0, (midRadMul (layerW Ws l n) (layerW Ws l n) s.lo s.hi n n 1).lo[i.toNat]!,
        (midRadMul (layerW Ws l n) (layerW Ws l n) s.lo s.hi n n 1).hi[i.toNat]!⟩
        (point (layerB bs l n)[i.toNat]!))) n
    exact ⟨h01, hne⟩
  · exact ⟨Or.inr rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The conclusion of a sound layer: an accepted result is a box of finite ordered intervals that
holds the layer's image of every point of the input box. -/
def LayerSound (Ws bs : Array Float) (n : ℕ) (l : ℕ) (s r : IntervalVec) : Prop :=
  r.status = 0 → BoxOK n r ∧
    ∀ z ∈ Set.Icc (vec n s.lo) (vec n s.hi), layerReal Ws bs n l z ∈ Set.Icc (vec n r.lo) (vec n r.hi)

/-- An affine result that holds `W z + b` for every `z` of an accepted box gives, through
`tanhBox`, a sound layer. -/
theorem layer_of_affine {Ws bs : Array Float} {n l : ℕ} {s : IntervalVec} {alo ahi : Array Float}
    {nn : UInt64} (hn : nn.toNat = n) (hs : BoxOK n s)
    (hf : ∀ i < n, Finite alo[i]!.toBits ∧ Finite ahi[i]!.toBits)
    (hA : ∀ z ∈ Set.Icc (vec n s.lo) (vec n s.hi),
      layerMat Ws n l *ᵥ z + layerVec bs n l ∈ Set.Icc (vec n alo) (vec n ahi)) :
    LayerSound Ws bs n l s (tanhBox alo ahi nn) := fun h => by
  subst hn
  have hord : ∀ i < nn.toNat, Finite alo[i]!.toBits ∧ Finite ahi[i]!.toBits ∧
      value alo[i]!.toBits ≤ value ahi[i]!.toBits := fun i hi' => by
    obtain ⟨b1, b2⟩ := hA _ (box_lo_mem hs)
    exact ⟨(hf i hi').1, (hf i hi').2, (b1 ⟨i, hi'⟩).trans (b2 ⟨i, hi'⟩)⟩
  obtain ⟨hb, ht⟩ := tanhBox_sound hord h
  exact ⟨hb, fun z hz => ht _ (hA z hz)⟩

theorem stepOutward_sound {Ws bs lo hi : Array Float} {n L : UInt64}
    (hV : ValidNet Ws bs lo hi n.toNat L.toNat) {l : UInt64} (hl : l.toNat < L.toNat)
    {s : IntervalVec} (hs : BoxOK n.toNat s) :
    LayerSound Ws bs n.toNat l.toNat s (stepOutward Ws bs n l s) := fun h => by
  have hn16 := hV.1
  have hl32 : l.toNat < 2 ^ 32 := hl.trans hV.2.1
  unfold stepOutward at h ⊢
  dsimp only at h ⊢
  by_cases ha : ((intervalAffine (layerW Ws l n) (layerB bs l n) s.lo s.hi n n).status == 0) = true
  · rw [ite_eq_left ha] at h ⊢
    simp only [beq_iff_eq] at ha
    obtain ⟨-, s1, s2, hf, hc⟩ := intervalAffine_sound
      (by rw [layerW_size Ws hn16]; nlinarith) (by rw [layerB_size]; exact n.toNat_lt)
      (by rw [hs.1]; exact n.toNat_lt) (by rw [hs.2.1]; exact n.toNat_lt) ha
    rw [mat_layerW Ws hn16 hl32, vec_layerB bs hn16 hl32] at hc
    exact layer_of_affine rfl hs hf hc h
  · rw [ite_eq_right ha] at h
    exact absurd h (by decide)

theorem stepInflated_sound {Ws bs lo hi : Array Float} {n L : UInt64}
    (hV : ValidNet Ws bs lo hi n.toNat L.toNat) {l : UInt64} (hl : l.toNat < L.toNat)
    {s : IntervalVec} (hs : BoxOK n.toNat s) :
    LayerSound Ws bs n.toNat l.toNat s (stepInflated Ws bs n l s) := fun h => by
  have hn16 := hV.1
  have hl32 : l.toNat < 2 ^ 32 := hl.trans hV.2.1
  unfold stepInflated at h ⊢
  dsimp only at h ⊢
  by_cases ha : ((intervalAffineInflated (layerW Ws l n) (layerB bs l n) s.lo s.hi n n).status ==
      0) = true
  · rw [ite_eq_left ha] at h ⊢
    simp only [beq_iff_eq] at ha
    obtain ⟨-, s1, s2, hf, hc⟩ := intervalAffineInflated_sound
      (by rw [layerW_size Ws hn16]; nlinarith) (by rw [layerB_size]; exact n.toNat_lt)
      (by rw [hs.1]; exact n.toNat_lt) (by rw [hs.2.1]; exact n.toNat_lt) ha
    rw [mat_layerW Ws hn16 hl32, vec_layerB bs hn16 hl32] at hc
    exact layer_of_affine rfl hs hf hc h
  · rw [ite_eq_right ha] at h
    exact absurd h (by decide)

/-- The matrix product with a column, as `midRadMul_sound` states it, is the matrix-vector
product. -/
theorem mul_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    (M * Matrix.of fun t (_ : Fin 1) => z t) i 0 = (M *ᵥ z) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem stepMidRad_sound {Ws bs lo hi : Array Float} {n L : UInt64}
    (hV : ValidNet Ws bs lo hi n.toNat L.toNat) {l : UInt64} (hl : l.toNat < L.toNat)
    {s : IntervalVec} (hs : BoxOK n.toNat s) :
    LayerSound Ws bs n.toNat l.toNat s (stepMidRad Ws bs n l s) := fun h => by
  have hn16 := hV.1
  have hl32 : l.toNat < 2 ^ 32 := hl.trans hV.2.1
  unfold stepMidRad at h ⊢
  dsimp only at h ⊢
  set r := midRadMul (layerW Ws l n) (layerW Ws l n) s.lo s.hi n n 1 with hr
  by_cases ha : (r.status == 0) = true
  swap
  · rw [ite_eq_right ha] at h
    exact absurd h (by decide)
  rw [ite_eq_left ha] at h ⊢
  simp only [beq_iff_eq] at ha
  have hW64 : (layerW Ws l n).size < 2 ^ 64 := by rw [layerW_size Ws hn16]; nlinarith
  obtain ⟨-, s1, s2, -, -, hf, hc⟩ := midRadMul_sound hW64 hW64
    (by rw [hs.1]; exact n.toNat_lt) (by rw [hs.2.1]; exact n.toNat_lt) ha
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mul_one] at s1 s2 hf
  -- the bias and the rows
  set rows := (LeanExe.build n fun i => tanhVal (add ⟨0, r.lo[i.toNat]!, r.hi[i.toNat]!⟩
    (point (layerB bs l n)[i.toNat]!))) with hrows
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec rows n
  have hall := hacc.mp h
  obtain ⟨c1, c2, hget⟩ := hshape h
  have row : ∀ i < n.toNat, rows[i]! = tanhVal (add ⟨0, r.lo[i]!, r.hi[i]!⟩
      (point (layerB bs l n)[i]!)) := fun i hi' => by
    rw [hrows, LeanExe.Dialect.build_get hi', ofNat_toNat (hi'.trans n.toNat_lt)]
  have fb := layerB_finite hV rfl hl
  -- every point of the box
  have key : ∀ z ∈ Set.Icc (vec n.toNat s.lo) (vec n.toNat s.hi), ∀ i : Fin n.toNat,
      Contains (tanhVal (add ⟨0, r.lo[i.val]!, r.hi[i.val]!⟩ (point (layerB bs l n)[i.val]!)))
        (layerReal Ws bs n.toNat l.toNat z i) := fun z hz i => by
    have hX : ∀ i t, mat n.toNat n.toNat (layerW Ws l n) i t ≤ mat n.toNat n.toNat (layerW Ws l n) i t ∧
        mat n.toNat n.toNat (layerW Ws l n) i t ≤ mat n.toNat n.toNat (layerW Ws l n) i t :=
      fun _ _ => ⟨le_rfl, le_rfl⟩
    have hY : ∀ (t : Fin n.toNat) (j : Fin 1), mat n.toNat 1 s.lo t j ≤
        (Matrix.of fun t (_ : Fin 1) => z t) t j ∧
        (Matrix.of fun t (_ : Fin 1) => z t) t j ≤ mat n.toNat 1 s.hi t j := fun t j => by
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp only [mat, Matrix.of_apply, Fin.val_zero, Nat.mul_one, Nat.add_zero]
      exact ⟨hz.1 t, hz.2 t⟩
    obtain ⟨b1, b2⟩ := hc (mat n.toNat n.toNat (layerW Ws l n)) (Matrix.of fun t (_ : Fin 1) => z t)
      hX hY i ⟨0, by decide⟩
    have e0 : ((mat n.toNat n.toNat (layerW Ws l n)) * Matrix.of fun t (_ : Fin 1) => z t) i
        ⟨0, by decide⟩ = (layerMat Ws n.toNat l.toNat *ᵥ z) i := by
      rw [← mat_layerW Ws hn16 hl32]
      exact mul_col _ z i
    rw [e0] at b1 b2
    simp only [mat] at b1 b2
    have hi1 : i.val * (1 : UInt64).toNat + 0 = i.val := by simp
    rw [hi1] at b1 b2
    have hcA : Encloses (⟨0, r.lo[i.val]!, r.hi[i.val]!⟩ : Interval)
        ((layerMat Ws n.toNat l.toNat *ᵥ z) i) := fun _ =>
      ⟨rfl, (hf i.val i.isLt).1, (hf i.val i.isLt).2.1, b1, b2⟩
    have hcB : Encloses (point (layerB bs l n)[i.val]!) (value (layerB bs l n)[i.val]!.toBits) :=
      fun hp => (point_sound hp).2
    have he := encloses_tanhVal (encloses_add hcA hcB)
    have hs' := hall i.val i.isLt
    rw [row i.val i.isLt] at hs'
    have hb : value (layerB bs l n)[i.val]!.toBits = layerVec bs n.toNat l.toNat i := by
      rw [← vec_layerB bs hn16 hl32]; rfl
    rw [hb] at he
    exact he hs'
  refine ⟨⟨c1, c2, fun i hi' => ?_⟩, fun z hz => ⟨fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨g1, g2⟩ := hget i hi'
    rw [row i hi'] at g1 g2
    obtain ⟨-, f1, f2, b1, b2⟩ := key _ (box_lo_mem hs) ⟨i, hi'⟩
    exact ⟨by rw [g1]; exact f1, by rw [g2]; exact f2, by rw [g1, g2]; exact b1.trans b2⟩
  · obtain ⟨g1, -⟩ := hget i.val i.isLt
    rw [row i.val i.isLt] at g1
    obtain ⟨-, -, -, b1, -⟩ := key z hz i
    show value (collect rows n).lo[i.val]!.toBits ≤ layerReal Ws bs n.toNat l.toNat z i
    rw [g1]
    exact b1
  · obtain ⟨-, g2⟩ := hget i.val i.isLt
    rw [row i.val i.isLt] at g2
    obtain ⟨-, -, -, -, b2⟩ := key z hz i
    show layerReal Ws bs n.toNat l.toNat z i ≤ value (collect rows n).hi[i.val]!.toBits
    rw [g2]
    exact b2

/-! ### The network -/

/-- The state of the loop after `k` layers. -/
def NetInv (Ws bs lo hi : Array Float) (n k : ℕ) (s : IntervalVec) : Prop :=
  (s.status = 0 ∨ s.status = 1) ∧ (s.status ≠ 0 → s.lo = #[] ∧ s.hi = #[]) ∧
    (s.status = 0 → BoxOK n s ∧ ∀ x ∈ Set.Icc (vec n lo) (vec n hi),
      netReal Ws bs n k x ∈ Set.Icc (vec n s.lo) (vec n s.hi))

/-- **The loop over the layers.**  For a step whose results have status 0 or 1, empty arrays unless
0, and sound layers on accepted boxes, the loop's result after `L` layers holds the network's
output for every input of the box. -/
theorem net_loop {Ws bs lo hi lo0 hi0 : Array Float} {n L : UInt64}
    (step : UInt64 → IntervalVec → IntervalVec)
    (hst : ∀ l s, ((step l s).status = 0 ∨ (step l s).status = 1) ∧
      ((step l s).status ≠ 0 → (step l s).lo = #[] ∧ (step l s).hi = #[]))
    (hso : ∀ l s, l.toNat < L.toNat → BoxOK n.toNat s →
      LayerSound Ws bs n.toNat l.toNat s (step l s))
    (h0 : BoxOK n.toNat ⟨0, lo0, hi0⟩) (hl0 : vec n.toNat lo0 = vec n.toNat lo)
    (hh0 : vec n.toNat hi0 = vec n.toNat hi) :
    NetInv Ws bs lo hi n.toNat L.toNat
      (LeanExe.loop L (⟨0, lo0, hi0⟩ : IntervalVec) fun l s => if s.status == 0 then step l s else s) := by
  refine LeanExe.Dialect.loop_induction (n := L) (init := (⟨0, lo0, hi0⟩ : IntervalVec))
    (f := fun l s => if s.status == 0 then step l s else s)
    (NetInv Ws bs lo hi n.toNat) ⟨Or.inl rfl, fun h => absurd rfl h, fun _ => ⟨h0, fun x hx => by
      show x ∈ Set.Icc (vec n.toNat lo0) (vec n.toNat hi0)
      rw [hl0, hh0]
      exact hx⟩⟩
    fun k s hk ih => ?_
  obtain ⟨h01, hem, hbox⟩ := ih
  by_cases hs0 : s.status = 0
  · have hc : (s.status == 0) = true := by simp [hs0]
    simp only [hc, ite_true]
    have hkk : (UInt64.ofNat k).toNat = k := ofNat_toNat (hk.trans L.toNat_lt)
    obtain ⟨hsb, hsx⟩ := hbox hs0
    obtain ⟨hst1, hst2⟩ := hst (UInt64.ofNat k) s
    refine ⟨hst1, hst2, fun hr => ?_⟩
    obtain ⟨hb, hl⟩ := hso (UInt64.ofNat k) s (by rw [hkk]; exact hk) hsb hr
    rw [hkk] at hl
    exact ⟨hb, fun x hx => hl _ (hsx x hx)⟩
  · have hc : (s.status == 0) = false := by simp [hs0]
    simp only [hc, Bool.false_eq_true, ite_false]
    exact ⟨h01, hem, fun h => absurd h hs0⟩

/-! ### The input check -/

theorem validNet_iff {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64) :
    validNet Ws bs lo hi n L = true ↔ ValidNet Ws bs lo hi n.toNat L.toNat := by
  unfold validNet ValidNet
  by_cases hs : (n < 65536 && L < 4294967296 && Ws.size.toUInt64 == L * (n * n) &&
      bs.size.toUInt64 == L * n) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, Bool.and_eq_true, allFinite_iff h1, allFinite_iff h2,
      validBox_iff h3 h4]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨hn, hL⟩, hW⟩, hb⟩ := hs
    have hn' : n.toNat < 2 ^ 16 := by simpa [UInt64.lt_iff_toNat_lt] using hn
    have hL' : L.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hL
    have hnn := sq_toNat hn'
    have hLnn : (L * (n * n)).toNat = L.toNat * (n.toNat * n.toNat) := by
      rw [UInt64.toNat_mul, hnn]
      exact Nat.mod_eq_of_lt (by nlinarith)
    have hLn : (L * n).toNat = L.toNat * n.toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (by nlinarith)
    have hW' : Ws.size = L.toNat * (n.toNat * n.toNat) := by
      rw [← hLnn, ← hW, toNat_toUInt64 h1]
    have hb' : bs.size = L.toNat * n.toNat := by
      rw [← hLn, ← hb, toNat_toUInt64 h2]
    rw [hW', hb']
    constructor
    · rintro ⟨⟨fW, fb⟩, sl, sh, hbox⟩
      exact ⟨hn', hL', rfl, rfl, sl, sh, fW, fb, hbox⟩
    · rintro ⟨-, -, -, -, sl, sh, fW, fb, hbox⟩
      exact ⟨⟨fW, fb⟩, sl, sh, hbox⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hn, hL, hW, hb, -⟩
    apply hs
    have hn' : n < 65536 := by simpa [UInt64.lt_iff_toNat_lt] using hn
    have hL' : L < 4294967296 := by simpa [UInt64.lt_iff_toNat_lt] using hL
    have hnn := sq_toNat (n := n) hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨hn', hL'⟩, ?_⟩, ?_⟩
    · apply UInt64.toNat_inj.mp
      rw [toNat_toUInt64 h1, hW, UInt64.toNat_mul, hnn]
      exact (Nat.mod_eq_of_lt (by nlinarith)).symm
    · apply UInt64.toNat_inj.mp
      rw [toNat_toUInt64 h2, hb, UInt64.toNat_mul]
      exact (Nat.mod_eq_of_lt (by nlinarith)).symm

theorem copyArr_get (xs : Array Float) {n : UInt64} {i : ℕ} (h : i < n.toNat) :
    (copyArr xs n)[i]! = xs[i]! := by
  rw [copyArr, LeanExe.Dialect.build_get h, ofNat_toNat (h.trans n.toNat_lt)]

theorem vec_copyArr (xs : Array Float) (n : UInt64) : vec n.toNat (copyArr xs n) = vec n.toNat xs := by
  funext i
  simp only [vec, copyArr_get xs i.isLt]

/-- The copies of the input box of valid input. -/
theorem input_box {Ws bs lo hi : Array Float} {n L : UInt64}
    (hV : ValidNet Ws bs lo hi n.toNat L.toNat) : BoxOK n.toNat ⟨0, copyArr lo n, copyArr hi n⟩ :=
  ⟨by simp [copyArr, LeanExe.Dialect.build_size], by simp [copyArr, LeanExe.Dialect.build_size],
    fun i hi' => by
      simp only [copyArr_get _ hi']
      exact hV.2.2.2.2.2.2.2.2 i hi'⟩

/-! ### Soundness of the three networks -/

/-- The common statement of the three networks. -/
def NetSpec (Ws bs lo hi : Array Float) (n L : ℕ) (r : IntervalVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidNet Ws bs lo hi n L) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 1 → ValidNet Ws bs lo hi n L) ∧
    (r.status = 0 → ValidNet Ws bs lo hi n L ∧ r.lo.size = n ∧ r.hi.size = n ∧
      (∀ i < n, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits ∧
        value r.lo[i]!.toBits ≤ value r.hi[i]!.toBits) ∧
      ∀ x ∈ Set.Icc (vec n lo) (vec n hi), netReal Ws bs n L x ∈ Set.Icc (vec n r.lo) (vec n r.hi))

theorem netSpec_of {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64)
    (step : UInt64 → IntervalVec → IntervalVec)
    (hst : ∀ l s, ((step l s).status = 0 ∨ (step l s).status = 1) ∧
      ((step l s).status ≠ 0 → (step l s).lo = #[] ∧ (step l s).hi = #[]))
    (hso : ValidNet Ws bs lo hi n.toNat L.toNat → ∀ l s, l.toNat < L.toNat → BoxOK n.toNat s →
      LayerSound Ws bs n.toNat l.toNat s (step l s)) :
    NetSpec Ws bs lo hi n.toNat L.toNat
      (if validNet Ws bs lo hi n L then
        LeanExe.loop L (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec) fun l s =>
          if s.status == 0 then step l s else s
      else ⟨3, #[], #[]⟩) := by
  by_cases hv : validNet Ws bs lo hi n L = true
  · rw [ite_eq_left hv]
    have hV := (validNet_iff h1 h2 h3 h4).mp hv
    obtain ⟨h01, hem, hbox⟩ := net_loop step hst (hso hV) (input_box hV) (vec_copyArr lo n)
      (vec_copyArr hi n)
    refine ⟨?_, ⟨fun h3' => ?_, fun hn => absurd hV hn⟩, hem, fun _ => hV, fun h0 => ?_⟩
    · rcases h01 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h01 with h | h <;> rw [h] at h3' <;> exact absurd h3' (by decide)
    · obtain ⟨⟨s1, s2, hf⟩, hc⟩ := hbox h0
      exact ⟨hV, s1, s2, hf, hc⟩
  · rw [ite_eq_right hv]
    have hn : ¬ValidNet Ws bs lo hi n.toNat L.toNat := fun hV =>
      hv ((validNet_iff h1 h2 h3 h4).mpr hV)
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hn, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- **Soundness of the network with outward rounding.** -/
theorem netOutward_sound {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64) :
    NetSpec Ws bs lo hi n.toNat L.toNat (netOutward Ws bs lo hi n L) :=
  netSpec_of h1 h2 h3 h4 _ (fun l s => stepOutward_status Ws bs n l s)
    fun hV _ _ hl hs => stepOutward_sound hV hl hs

/-- **Soundness of the network with error inflation.** -/
theorem netInflated_sound {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64) :
    NetSpec Ws bs lo hi n.toNat L.toNat (netInflated Ws bs lo hi n L) :=
  netSpec_of h1 h2 h3 h4 _ (fun l s => stepInflated_status Ws bs n l s)
    fun hV _ _ hl hs => stepInflated_sound hV hl hs

/-- **Soundness of the network with the midpoint-radius product.** -/
theorem netMidRad_sound {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64) :
    NetSpec Ws bs lo hi n.toNat L.toNat (netMidRad Ws bs lo hi n L) :=
  netSpec_of h1 h2 h3 h4 _ (fun l s => stepMidRad_status Ws bs n l s)
    fun hV _ _ hl hs => stepMidRad_sound hV hl hs

end Library.Numerics.LinearAlgebra.TanhNet
