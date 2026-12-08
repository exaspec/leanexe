module

public import Library.Numerics.Interval.Crown.RealProof
public import Library.Numerics.Interval.Crown.Program
public import Library.Numerics.LinearAlgebra.Interval.Proof
public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec

@[expose] public section

/-!
The layout of the network in the flat arrays.  With every size below `2^16` and at most 1024 sizes,
the offsets that the program sums in `UInt64` equal `wOff` and `bOff` (`wOffAt_toNat`,
`bOffAt_toNat`), and the arrays `weights`, `weightsT`, and `biases` of map `k` hold the weights by
rows, the weights by columns, and the biases of `Spec.lean`'s layout (`mat_weights`,
`mat_weightsT`, `biases_val`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine

/-- Sizes below `2^16`, at most 1024 of them. -/
def Dims (ns : Array UInt64) : Prop := ns.size ≤ 1024 ∧ ∀ k < ns.size, dim ns k < 2 ^ 16

theorem Dims.lt {ns : Array UInt64} (h : Dims ns) (k : ℕ) : dim ns k < 2 ^ 16 := by
  by_cases hk : k < ns.size
  · exact h.2 k hk
  · have : ns[k]! = default := by simp [hk]
    unfold dim; rw [this]; decide

theorem wOff_le {ns : Array UInt64} (h : Dims ns) (k : ℕ) : wOff ns k ≤ k * 2 ^ 32 := by
  induction k with
  | zero => simp [wOff]
  | succ k ih =>
    have a := h.lt (k + 1)
    have b := h.lt k
    have : dim ns (k + 1) * dim ns k ≤ 2 ^ 32 := by
      calc dim ns (k + 1) * dim ns k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul a.le b.le
        _ = 2 ^ 32 := by norm_num
    show wOff ns k + dim ns (k + 1) * dim ns k ≤ (k + 1) * 2 ^ 32
    nlinarith

theorem bOff_le {ns : Array UInt64} (h : Dims ns) (k : ℕ) : bOff ns k ≤ k * 2 ^ 16 := by
  induction k with
  | zero => simp [bOff]
  | succ k ih =>
    have a := h.lt (k + 1)
    show bOff ns k + dim ns (k + 1) ≤ (k + 1) * 2 ^ 16
    nlinarith

theorem dim_eq (ns : Array UInt64) (k : ℕ) : ns[k]!.toNat = dim ns k := rfl

theorem wOffAt_toNat {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k ≤ 1024) :
    (wOffAt ns (UInt64.ofNat k)).toNat = wOff ns k := by
  unfold wOffAt
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k) (init := (0 : UInt64))
    (f := fun j acc => acc + ns[(j + 1).toNat]! * ns[j.toNat]!)
    (fun j acc => j ≤ k → acc.toNat = wOff ns j) (fun _ => by simp [wOff])
    (fun j acc hj ih hjk => by
      rw [ofNat_toNat (by omega : k < 2 ^ 64)] at hj
      have e1 : (UInt64.ofNat j + 1).toNat = j + 1 := by
        rw [UInt64.toNat_add, ofNat_toNat (by omega)]; simp; omega
      have e2 : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
      have ha := ih (by omega)
      have w1 := wOff_le h j
      have d1 := h.lt (j + 1)
      have d2 := h.lt j
      have hp : dim ns (j + 1) * dim ns j < 2 ^ 32 := by
        calc dim ns (j + 1) * dim ns j < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' d1 d2
          _ = 2 ^ 32 := by norm_num
      rw [UInt64.toNat_add, UInt64.toNat_mul, e1, e2, dim_eq, dim_eq, ha]
      have : dim ns (j + 1) * dim ns j % 2 ^ 64 = dim ns (j + 1) * dim ns j :=
        Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.mod_eq_of_lt (by nlinarith)]
      rfl)
  rw [ofNat_toNat (by omega : k < 2 ^ 64)] at key
  exact key le_rfl

theorem bOffAt_toNat {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k ≤ 1024) :
    (bOffAt ns (UInt64.ofNat k)).toNat = bOff ns k := by
  unfold bOffAt
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k) (init := (0 : UInt64))
    (f := fun j acc => acc + ns[(j + 1).toNat]!)
    (fun j acc => j ≤ k → acc.toNat = bOff ns j) (fun _ => by simp [bOff])
    (fun j acc hj ih hjk => by
      rw [ofNat_toNat (by omega : k < 2 ^ 64)] at hj
      have e1 : (UInt64.ofNat j + 1).toNat = j + 1 := by
        rw [UInt64.toNat_add, ofNat_toNat (by omega)]; simp; omega
      have ha := ih (by omega)
      have w1 := bOff_le h j
      have d1 := h.lt (j + 1)
      rw [UInt64.toNat_add, e1, dim_eq, ha, Nat.mod_eq_of_lt (by nlinarith)]
      rfl)
  rw [ofNat_toNat (by omega : k < 2 ^ 64)] at key
  exact key le_rfl

/-- The weights of map `k` by rows. -/
theorem weights_get {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    {e : ℕ} (he : e < dim ns (k + 1) * dim ns k) :
    (weights W ns (UInt64.ofNat k))[e]! = W[wOff ns k + e]! := by
  have d1 := h.lt (k + 1)
  have d2 := h.lt k
  have hp : dim ns (k + 1) * dim ns k < 2 ^ 32 := by
    calc dim ns (k + 1) * dim ns k < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' d1 d2
      _ = 2 ^ 32 := by norm_num
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  have hlt : e < (ns[(UInt64.ofNat k + 1).toNat]! * ns[(UInt64.ofNat k).toNat]!).toNat := by
    rw [UInt64.toNat_mul, ek1, ek, dim_eq, dim_eq, Nat.mod_eq_of_lt (by omega)]; exact he
  unfold weights
  rw [LeanExe.Dialect.build_get hlt]
  have w1 := wOff_le h k
  rw [UInt64.toNat_add, wOffAt_toNat h (by omega), ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by nlinarith)]

theorem weights_size {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024) :
    (weights W ns (UInt64.ofNat k)).size = dim ns (k + 1) * dim ns k := by
  have d1 := h.lt (k + 1)
  have d2 := h.lt k
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  unfold weights
  rw [LeanExe.Dialect.build_size, UInt64.toNat_mul, ek1, ek, dim_eq, dim_eq,
    Nat.mod_eq_of_lt (by nlinarith)]

/-- The weights of map `k` by columns. -/
theorem weightsT_get {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    {i j : ℕ} (hi : i < dim ns (k + 1)) (hj : j < dim ns k) :
    (weightsT W ns (UInt64.ofNat k))[j * dim ns (k + 1) + i]! =
      W[wOff ns k + i * dim ns k + j]! := by
  have d1 := h.lt (k + 1)
  have d2 := h.lt k
  set m := dim ns (k + 1) with hm
  set n := dim ns k with hn
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  have he : j * m + i < n * m := by nlinarith
  have hlt : j * m + i <
      (ns[(UInt64.ofNat k).toNat]! * ns[(UInt64.ofNat k + 1).toNat]!).toNat := by
    rw [UInt64.toNat_mul, ek1, ek, dim_eq, dim_eq, Nat.mod_eq_of_lt (by nlinarith)]; exact he
  unfold weightsT
  rw [LeanExe.Dialect.build_get hlt]
  have w1 := wOff_le h k
  have em : (j * m + i) % m = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have ed : (j * m + i) / m = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have eo := wOffAt_toNat h (k := k) (by omega)
  have key : (wOffAt ns (UInt64.ofNat k) +
      UInt64.ofNat (j * m + i) % ns[(UInt64.ofNat k + 1).toNat]! * ns[(UInt64.ofNat k).toNat]! +
      UInt64.ofNat (j * m + i) / ns[(UInt64.ofNat k + 1).toNat]!).toNat =
      wOff ns k + i * n + j := by
    rw [ek1, ek]
    have hjm : j * m + i < 2 ^ 32 := by nlinarith
    have h1 : (UInt64.ofNat (j * m + i)).toNat = j * m + i := ofNat_toNat (by omega)
    have h2 : (UInt64.ofNat (j * m + i) % ns[k + 1]!).toNat = i := by
      rw [UInt64.toNat_mod, h1, dim_eq, em]
    have h3 : (UInt64.ofNat (j * m + i) / ns[k + 1]!).toNat = j := by
      rw [UInt64.toNat_div, h1, dim_eq, ed]
    have h4 : (UInt64.ofNat (j * m + i) % ns[k + 1]! * ns[k]!).toNat = i * n := by
      rw [UInt64.toNat_mul, h2, dim_eq, Nat.mod_eq_of_lt (by nlinarith)]
    rw [UInt64.toNat_add, UInt64.toNat_add, h3, h4, eo]
    have hin : i * n < 2 ^ 32 := by nlinarith
    have b1 : wOff ns k + i * n < 2 ^ 64 := by nlinarith
    rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt (by omega)]
  rw [key]

theorem weightsT_size {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ}
    (hk : k < 1024) :
    (weightsT W ns (UInt64.ofNat k)).size = dim ns k * dim ns (k + 1) := by
  have d1 := h.lt (k + 1)
  have d2 := h.lt k
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  unfold weightsT
  rw [LeanExe.Dialect.build_size, UInt64.toNat_mul, ek1, ek, dim_eq, dim_eq,
    Nat.mod_eq_of_lt (by nlinarith)]

/-- The biases of map `k`. -/
theorem biases_get {b : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    {i : ℕ} (hi : i < dim ns (k + 1)) :
    (biases b ns (UInt64.ofNat k))[i]! = b[bOff ns k + i]! := by
  have d1 := h.lt (k + 1)
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  have hlt : i < (ns[(UInt64.ofNat k + 1).toNat]!).toNat := by rw [ek1, dim_eq]; exact hi
  unfold biases
  rw [LeanExe.Dialect.build_get hlt]
  have w1 := bOff_le h k
  rw [UInt64.toNat_add, bOffAt_toNat h (by omega), ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by nlinarith)]

theorem biases_size {b : Array Float} {ns : Array UInt64} {k : ℕ} (hk : k < 1024) :
    (biases b ns (UInt64.ofNat k)).size = dim ns (k + 1) := by
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have ek1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, ek]; simp; omega
  unfold biases
  rw [LeanExe.Dialect.build_size, ek1, dim_eq]

/-- `mat` of the weights of map `k` is `wt`. -/
theorem mat_weights {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    (i : Fin (dim ns (k + 1))) (j : Fin (dim ns k)) :
    mat (dim ns (k + 1)) (dim ns k) (weights W ns (UInt64.ofNat k)) i j = wt W ns k i j := by
  unfold mat wt val
  have := i.isLt
  have := j.isLt
  rw [weights_get h hk (by nlinarith), Nat.add_assoc]

/-- `mat` of the transposed weights of map `k` is `wt` with the indices exchanged. -/
theorem mat_weightsT {W : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    (j : Fin (dim ns k)) (i : Fin (dim ns (k + 1))) :
    mat (dim ns k) (dim ns (k + 1)) (weightsT W ns (UInt64.ofNat k)) j i = wt W ns k i j := by
  unfold mat wt val
  rw [weightsT_get h hk i.isLt j.isLt]

theorem biases_val {b : Array Float} {ns : Array UInt64} (h : Dims ns) {k : ℕ} (hk : k < 1024)
    {i : ℕ} (hi : i < dim ns (k + 1)) : val (biases b ns (UInt64.ofNat k)) i = bs b ns k i := by
  unfold bs val
  rw [biases_get h hk hi]

end Library.Numerics.Interval.Crown
