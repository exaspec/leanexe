module

public import Library.Numerics.Poisson.Learned.Real
public import Library.Numerics.Integration.Spec
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas
public import Mathlib.Tactic

@[expose] public section

/-!
The mesh of the checker.  For `m` a power of two from 1 to 256, point `k` of `meshPoints m` is the
binary64 quotient of `⌊k / 2⌋` and `m`, and `mesh_value` states that it is finite and equals
`⌊k / 2⌋ / m` exactly.  The proof decides, in the kernel, the equation
`scaledValue (q / m) · m = q · 2^1074` for each of the 520 pairs of `m` and `k` (`mesh_table`), and
`value` divides the scaled value by `2^1074`.  `mesh_valid` states that the mesh is a mesh of
`[0, 1]` in the sense of the integrator's `ValidNodes`, whose repeated points the predicate admits.
-/

namespace Library.Numerics.Poisson.Learned

set_option exponentiation.threshold 4096

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Integration (node ValidNodes)

/-- Point `k` of `meshPoints m`. -/
def meshWord (m k : UInt64) : Float := (k / 2).toFloat / m.toFloat

/-- The check of one point: finite, with `scaledValue (q / m) · m = q · 2^1074` for `q = ⌊k / 2⌋`. -/
def meshOk (m k : UInt64) : Bool :=
  Wasm.IEEE64.isFinite (meshWord m k).toBits &&
    Wasm.IEEE64.scaledValue (meshWord m k).toBits * (m.toNat : Int) ==
      ((k.toNat / 2 : ℕ) : Int) * 2 ^ 1074

set_option maxRecDepth 100000 in
/-- Every point of every mesh of `2^j` cells, `j ≤ 8`, passes the check. -/
theorem mesh_table : ∀ j < 9, ∀ k < 2 * 2 ^ j + 2,
    meshOk (UInt64.ofNat (2 ^ j)) (UInt64.ofNat k) = true := by
  decide +kernel

/-- The counts of cells that the checker accepts. -/
def CellCount (m : UInt64) : Prop := ∃ j ≤ 8, m.toNat = 2 ^ j

theorem meshPoints_size (m : UInt64) (hm : CellCount m) :
    (meshPoints m).size = 2 * m.toNat + 2 := by
  obtain ⟨j, hj, e⟩ := hm
  have : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
  rw [meshPoints, LeanExe.Dialect.build_size, UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

theorem meshPoints_get {m : UInt64} (hm : CellCount m) {k : ℕ} (hk : k < 2 * m.toNat + 2) :
    (meshPoints m)[k]! = meshWord m (UInt64.ofNat k) := by
  have hs := meshPoints_size m hm
  unfold meshPoints at hs ⊢
  rw [LeanExe.Dialect.build_size] at hs
  exact LeanExe.Dialect.build_get (by omega)

/-- Point `k` of the mesh is finite and equals `⌊k / 2⌋ / m`. -/
theorem mesh_value {m : UInt64} (hm : CellCount m) {k : ℕ} (hk : k < 2 * m.toNat + 2) :
    Finite (meshPoints m)[k]!.toBits ∧
      value (meshPoints m)[k]!.toBits = ((k / 2 : ℕ) : ℝ) / (m.toNat : ℝ) := by
  obtain ⟨j, hj, e⟩ := hm
  have hm' : m = UInt64.ofNat (2 ^ j) := by
    apply UInt64.toNat_inj.mp
    rw [e, UInt64.toNat_ofNat_of_lt' (by
      have : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
      simp only [UInt64.size]; omega)]
  have hkw : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
    have : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
    simp only [UInt64.size]; omega)
  have hc := mesh_table j (by omega) k (by rw [← e]; exact hk)
  rw [← hm'] at hc
  rw [meshPoints_get ⟨j, hj, e⟩ hk]
  unfold meshOk at hc
  rw [Bool.and_eq_true, beq_iff_eq, hkw] at hc
  obtain ⟨hf, hv⟩ := hc
  refine ⟨hf, ?_⟩
  have hmpos : (0 : ℝ) < (m.toNat : ℝ) := by rw [e]; positivity
  have hv' : (Wasm.IEEE64.scaledValue (meshWord m (UInt64.ofNat k)).toBits : ℝ) * (m.toNat : ℝ) =
      ((k / 2 : ℕ) : ℝ) * 2 ^ 1074 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hv
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at this
    exact this
  rw [value, eq_div_iff hmpos.ne', div_mul_eq_mul_div, hv']
  field_simp

/-- The value of point `k` as a node of the integrator. -/
theorem mesh_node {m : UInt64} (hm : CellCount m) {k : ℕ} (hk : k < 2 * m.toNat + 2) :
    node (meshPoints m) k = ((k / 2 : ℕ) : ℝ) / (m.toNat : ℝ) :=
  (mesh_value hm hk).2

theorem cellCount_pos {m : UInt64} (hm : CellCount m) : 1 ≤ m.toNat ∧ m.toNat ≤ 256 := by
  obtain ⟨j, hj, e⟩ := hm
  have : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

/-- The mesh is a mesh of `[0, 1]`: finite points from 0 to 1, each at most the next. -/
theorem mesh_valid {m : UInt64} (hm : CellCount m) : ValidNodes (meshPoints m) 0.0 1.0 := by
  have hs := meshPoints_size m hm
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  have hmpos : (0 : ℝ) < (m.toNat : ℝ) := by exact_mod_cast h1
  refine ⟨by omega, by unfold CodeLib.IEEE64.Finite; decide +kernel, by unfold CodeLib.IEEE64.Finite; decide +kernel,
    fun i hi => (mesh_value hm (by omega)).1, ?_, ?_, fun i hi => ?_⟩
  · rw [mesh_node hm (by omega), zero_value]
    simp
  · rw [mesh_node hm (by omega), one_value, hs]
    have : (2 * m.toNat + 2 - 1) / 2 = m.toNat := by omega
    rw [this]
    exact div_self hmpos.ne'
  · rw [mesh_node hm (by omega), mesh_node hm (by omega)]
    apply div_le_div_of_nonneg_right _ hmpos.le
    exact_mod_cast Nat.div_le_div_right (by omega)

end Library.Numerics.Poisson.Learned
