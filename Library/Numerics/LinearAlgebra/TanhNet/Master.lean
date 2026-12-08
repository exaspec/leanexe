module

public import Library.Numerics.LinearAlgebra.TanhNet.Compiled
public import Library.Numerics.LinearAlgebra.TanhNet.Proof
public import Verified.Master
public import Verified.ChargeFacts

@[expose] public section

/-!
The master theorems of the networks: the exports `netOutward`, `netInflated`, and `netMidRad` of
`compiled.module`, called from a ready store on any arrays and words, return without a trap,
allocating at most 112 bytes on invalid input and `L (8 n² + 88 n + 448) + 16 n + 112` bytes, or
`L (24 n² + 136 n + 784) + 16 n + 112` bytes for `netMidRad`, otherwise, a vector of intervals whose
status and ends the theorems relate to the network of `Spec.lean`.  Each layer's bound comes from
the generated bounds of its calls, and `Verified.loopCost_const_le` sums them over the layers.  An
array in memory has fewer than `2^29` elements, which gives the size conditions of the soundness
theorems.
-/

namespace Library.Numerics.LinearAlgebra.TanhNet

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval (vec)
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)
open CodeLib.IEEE64 (value Finite)

theorem netOutward_export :
    ({ name := "netOutward", funcIdx := 61 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem netInflated_export :
    ({ name := "netInflated", funcIdx := 62 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem netMidRad_export :
    ({ name := "netMidRad", funcIdx := 63 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Allocation -/

theorem sq_le (n : UInt64) : (n * n).toNat ≤ n.toNat * n.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_le _ _

theorem tanhBox_bound_le (lo hi : Array Float) (n : UInt64) :
    compiled.tanhBox.bound (lo, hi, n) ≤ 40 * n.toNat + 168 := by
  rw [compiled.tanhBox.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem intervalAffine_bound_le (W b lo hi : Array Float) (m n : UInt64) :
    compiled.intervalAffine.bound (W, b, lo, hi, m, n) ≤ 40 * m.toNat + 168 := by
  rw [compiled.intervalAffine.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem intervalAffineInflated_bound_le (W b lo hi : Array Float) (m n : UInt64) :
    compiled.intervalAffineInflated.bound (W, b, lo, hi, m, n) ≤ 40 * m.toNat + 168 := by
  rw [compiled.intervalAffineInflated.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem midRadMul_bound_le (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) :
    compiled.midRadMul.bound (Alo, Ahi, Blo, Bhi, m, k, p) ≤
      16 * (m.toNat * k.toNat + k.toNat * p.toNat) + 72 * (m.toNat * p.toNat) + 504 := by
  have h1 : (m * k).toNat ≤ m.toNat * k.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have h2 : (k * p).toNat ≤ k.toNat * p.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have h3 : (m * p).toNat ≤ m.toNat * p.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.midRadMul.bound_eq, compiled.collectMR.bound_eq, compiled.midArr.bound_eq,
    compiled.radArr.bound_eq, compiled.midArr.bound_eq, compiled.radArr.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem stepOutward_bound_le (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    compiled.stepOutward.bound (Ws, bs, n, l, s) ≤ 8 * (n.toNat * n.toNat) + 88 * n.toNat + 448 := by
  have h1 := sq_le n
  have h2 := intervalAffine_bound_le (layerW Ws l n) (layerB bs l n) s.lo s.hi n n
  rw [compiled.stepOutward.bound_eq, compiled.layerW.bound_eq, compiled.layerB.bound_eq]
  split_ifs
  · have h3 := tanhBox_bound_le
      (Library.Numerics.LinearAlgebra.Interval.Affine.intervalAffine (layerW Ws l n)
        (layerB bs l n) s.lo s.hi n n).lo
      (Library.Numerics.LinearAlgebra.Interval.Affine.intervalAffine (layerW Ws l n)
        (layerB bs l n) s.lo s.hi n n).hi n
    simp only [Verified.blockCost_eq] at *
    omega
  · simp only [Verified.blockCost_eq, UInt64.toNat_zero] at *
    omega

theorem stepInflated_bound_le (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    compiled.stepInflated.bound (Ws, bs, n, l, s) ≤ 8 * (n.toNat * n.toNat) + 88 * n.toNat + 448 := by
  have h1 := sq_le n
  have h2 := intervalAffineInflated_bound_le (layerW Ws l n) (layerB bs l n) s.lo s.hi n n
  rw [compiled.stepInflated.bound_eq, compiled.layerW.bound_eq, compiled.layerB.bound_eq]
  split_ifs
  · have h3 := tanhBox_bound_le
      (Library.Numerics.LinearAlgebra.Inflated.Affine.intervalAffineInflated (layerW Ws l n)
        (layerB bs l n) s.lo s.hi n n).lo
      (Library.Numerics.LinearAlgebra.Inflated.Affine.intervalAffineInflated (layerW Ws l n)
        (layerB bs l n) s.lo s.hi n n).hi n
    simp only [Verified.blockCost_eq] at *
    omega
  · simp only [Verified.blockCost_eq, UInt64.toNat_zero] at *
    omega

theorem stepMidRad_bound_le (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) :
    compiled.stepMidRad.bound (Ws, bs, n, l, s) ≤
      24 * (n.toNat * n.toNat) + 136 * n.toNat + 784 := by
  have h1 := sq_le n
  have h2 := midRadMul_bound_le (layerW Ws l n) (layerW Ws l n) s.lo s.hi n n 1
  rw [compiled.stepMidRad.bound_eq, compiled.layerW.bound_eq, compiled.layerB.bound_eq,
    compiled.collect.bound_eq]
  simp only [UInt64.toNat_one, Nat.mul_one] at h2
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] at * <;> omega

/-- The common bound of the three networks' generated bounds: a pass allocates at most `c` bytes. -/
theorem net_bound_le {Ws bs lo hi : Array Float} {n L : UInt64} {c : ℕ}
    (step : UInt64 → IntervalVec → IntervalVec) (B : Array Float × Array Float × UInt64 × UInt64 ×
      IntervalVec → ℕ) (hB : ∀ l s, B (Ws, bs, n, l, s) ≤ c) :
    (if validNet Ws bs lo hi n L = true then
      compiled.copyArr.bound (lo, n) + compiled.copyArr.bound (hi, n) +
        Verified.loopCost (fun _ => 0) (fun _ => true)
          (fun a b => if (b.status == 0) = true then B (Ws, bs, n, a, b) else 0)
          (fun l s => if (s.status == 0) = true then step l s else s) L.toNat 0
          (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec)
      else Verified.blockCost (UInt64.toNat 0) + Verified.blockCost (UInt64.toNat 0)) ≤
      L.toNat * c + 16 * n.toNat + 112 := by
  split_ifs
  · have h := Verified.loopCost_const_le (C := fun _ : IntervalVec => true) c
      (BA := fun a b => if (b.status == 0) = true then B (Ws, bs, n, a, b) else 0)
      (fun i s => by split_ifs <;> simp [hB]) L.toNat 0
      (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec)
      (F := fun l s => if (s.status == 0) = true then step l s else s)
    rw [compiled.copyArr.bound_eq, compiled.copyArr.bound_eq]
    simp only [Verified.blockCost_eq]
    omega
  · simp [Verified.blockCost_eq]

/-- On invalid input of arrays below `2^64` elements, the allocation is that of the two empty arrays
of the result. -/
theorem net_invalid {Ws bs lo hi : Array Float} {n L : UInt64} (h1 : Ws.size < 2 ^ 64)
    (h2 : bs.size < 2 ^ 64) (h3 : lo.size < 2 ^ 64) (h4 : hi.size < 2 ^ 64)
    (hn : ¬ValidNet Ws bs lo hi n.toNat L.toNat) : validNet Ws bs lo hi n L = false :=
  Bool.eq_false_iff.mpr fun e => hn ((validNet_iff h1 h2 h3 h4).mp e)

open scoped Classical in
/-- The allocation of `netOutward`: 112 bytes on invalid input, `L (8 n² + 88 n + 448) + 16 n + 112`
otherwise. -/
theorem netOutward_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.netOutward.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
      else x.2.2.2.2.2.toNat * (8 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          88 * x.2.2.2.2.1.toNat + 448) + 16 * x.2.2.2.2.1.toNat + 112 := by
  obtain ⟨Ws, bs, lo, hi, n, L⟩ := x
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4, hn⟩ := h
    rw [compiled.netOutward.bound_eq, net_invalid h1 h2 h3 h4 hn]
    simp [Verified.blockCost_eq]
  · rw [compiled.netOutward.bound_eq]
    exact net_bound_le _ _ fun l s => stepOutward_bound_le Ws bs n l s

open scoped Classical in
/-- The allocation of `netInflated`: 112 bytes on invalid input, `L (8 n² + 88 n + 448) + 16 n + 112`
otherwise. -/
theorem netInflated_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.netInflated.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
      else x.2.2.2.2.2.toNat * (8 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          88 * x.2.2.2.2.1.toNat + 448) + 16 * x.2.2.2.2.1.toNat + 112 := by
  obtain ⟨Ws, bs, lo, hi, n, L⟩ := x
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4, hn⟩ := h
    rw [compiled.netInflated.bound_eq, net_invalid h1 h2 h3 h4 hn]
    simp [Verified.blockCost_eq]
  · rw [compiled.netInflated.bound_eq]
    exact net_bound_le _ _ fun l s => stepInflated_bound_le Ws bs n l s

open scoped Classical in
/-- The allocation of `netMidRad`: 112 bytes on invalid input, `L (24 n² + 136 n + 784) + 16 n + 112`
otherwise. -/
theorem netMidRad_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.netMidRad.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
      else x.2.2.2.2.2.toNat * (24 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          136 * x.2.2.2.2.1.toNat + 784) + 16 * x.2.2.2.2.1.toNat + 112 := by
  obtain ⟨Ws, bs, lo, hi, n, L⟩ := x
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4, hn⟩ := h
    rw [compiled.netMidRad.bound_eq, net_invalid h1 h2 h3 h4 hn]
    simp [Verified.blockCost_eq]
  · rw [compiled.netMidRad.bound_eq]
    exact net_bound_le _ _ fun l s => stepMidRad_bound_le Ws bs n l s

/-! ### Master theorems -/

/-- The relation that the three master theorems state between the arguments `x` and the result
`r`. -/
abbrev NetPost (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64)
    (r : IntervalVec) : Prop :=
  let Ws := x.1
  let bs := x.2.1
  let lo := x.2.2.1
  let hi := x.2.2.2.1
  let n := x.2.2.2.2.1.toNat
  let L := x.2.2.2.2.2.toNat
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidNet Ws bs lo hi n L) ∧
  (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
  (r.status = 1 → ValidNet Ws bs lo hi n L) ∧
  (r.status = 0 → ValidNet Ws bs lo hi n L ∧ r.lo.size = n ∧ r.hi.size = n ∧
    (∀ i < n, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits ∧
      value r.lo[i]!.toBits ≤ value r.hi[i]!.toBits) ∧
    ∀ z ∈ Set.Icc (vec n lo) (vec n hi), netReal Ws bs n L z ∈ Set.Icc (vec n r.lo) (vec n r.hi))

open scoped Classical in
/-- **The network with outward rounding.**  The export `netOutward`, called on arrays `Ws`, `bs`,
`lo`, and `hi` of binary64 words and words `n` and `L`, returns without a trap, allocating at most
112 bytes on invalid input of arrays below `2^64` elements, which every array in memory is, and
`L (8 n² + 88 n + 448) + 16 n + 112` bytes otherwise, a vector `r` of intervals with a status 0, 1,
or 3; status 3 exactly when the input is not `ValidNet`, status 1 only on valid input, and empty
arrays unless the status is 0.  An accepted `r` comes from valid input and holds `n` finite ordered
intervals that contain, for every real `x` with `lo ≤ x ≤ hi`, the output `netReal Ws bs n L x` of
the network of `L` layers `x ↦ tanh (W_l x + b_l)` whose weights and biases are the exact values of
the words of `Ws` and `bs`. -/
theorem netOutward_master :
    Verified.Master compiled.module compiled.tables "netOutward"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
        else x.2.2.2.2.2.toNat * (8 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          88 * x.2.2.2.2.1.toNat + 448) + 16 * x.2.2.2.2.1.toNat + 112)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      NetPost :=
  .of_trapFree (.ofA compiled.netOutward.trapFree) nofun netOutward_export
    (fun x _ _ _ h => h.mono (netOutward_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (netOutward_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      netOutward_sound (by simpa using h1.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h2.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h3.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h4.values.size_lt_memory32.trans (by norm_num))

open scoped Classical in
/-- **The network with error inflation.**  The export `netInflated` satisfies the statement of
`netOutward_master`, with the same allocation bound.  The statement does not name the affine map:
the program `netInflated`, which the export computes, applies the error-inflated affine map
`intervalAffineInflated` in each layer. -/
theorem netInflated_master :
    Verified.Master compiled.module compiled.tables "netInflated"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
        else x.2.2.2.2.2.toNat * (8 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          88 * x.2.2.2.2.1.toNat + 448) + 16 * x.2.2.2.2.1.toNat + 112)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      NetPost :=
  .of_trapFree (.ofA compiled.netInflated.trapFree) nofun netInflated_export
    (fun x _ _ _ h => h.mono (netInflated_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (netInflated_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      netInflated_sound (by simpa using h1.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h2.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h3.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h4.values.size_lt_memory32.trans (by norm_num))

open scoped Classical in
/-- **The network with the midpoint-radius product.**  The export `netMidRad` satisfies the
statement of `netOutward_master` with an allocation of at most `L (24 n² + 136 n + 784) + 16 n + 112`
bytes on valid input.  The statement does not name the affine map: the program `netMidRad`, which
the export computes, applies the midpoint-radius product `midRadMul` to the point matrix `W_l` and
the box and adds the bias with the interval library's `add` in each layer. -/
theorem netMidRad_master :
    Verified.Master compiled.module compiled.tables "netMidRad"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
        else x.2.2.2.2.2.toNat * (24 * (x.2.2.2.2.1.toNat * x.2.2.2.2.1.toNat) +
          136 * x.2.2.2.2.1.toNat + 784) + 16 * x.2.2.2.2.1.toNat + 112)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      NetPost :=
  .of_trapFree (.ofA compiled.netMidRad.trapFree) nofun netMidRad_export
    (fun x _ _ _ h => h.mono (netMidRad_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (netMidRad_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      netMidRad_sound (by simpa using h1.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h2.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h3.values.size_lt_memory32.trans (by norm_num))
        (by simpa using h4.values.size_lt_memory32.trans (by norm_num))

#print axioms netOutward_master
#print axioms netInflated_master
#print axioms netMidRad_master
#print axioms netOutward_sound
#print axioms netInflated_sound
#print axioms netMidRad_sound

end Library.Numerics.LinearAlgebra.TanhNet
