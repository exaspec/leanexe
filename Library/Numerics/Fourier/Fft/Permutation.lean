module

public import Library.Numerics.Fourier.Fft.Partition
public import Library.Numerics.Fourier.Fft.Workers

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open LeanExe.Dialect

namespace Exact

theorem bitrev_half (m q : ℕ) :
    bitrev m q = bitrev m (q / 2) / 2 + q % 2 * (2 ^ m / 2) := by
  cases m with
  | zero => simp [bitrev]
  | succ m =>
    have h := bitrev_two_mul_add m (q / 2) (q % 2) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at h
    rw [h, bitrev, pow_succ, Nat.mul_div_cancel _ (by decide)]
    omega

theorem bitrev_zero (m : ℕ) : bitrev m 0 = 0 := by
  induction m <;> simp_all [bitrev]

end Exact

namespace Partition

theorem next_rev {m i : ℕ} (hm : m < 62) (hi : i < 2 ^ m)
    (out : Array UInt64) (get : ∀ j < i, out[j]!.toNat = Exact.bitrev m j) :
    let a := UInt64.ofNat i
    let n := UInt64.ofNat (2 ^ m)
    (if a == 0 then 0 else out[(a / 2).toNat]! / 2 + a % 2 * (n / 2)).toNat =
      Exact.bitrev m i := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  dsimp only
  by_cases hz : i = 0
  · subst i
    rw [Exact.bitrev_zero]
    rfl
  have ne : UInt64.ofNat i ≠ 0 := by
    intro h
    have := congrArg UInt64.toNat h
    rw [toNat_ofNat_lt (by omega), UInt64.toNat_zero] at this
    contradiction
  rw [ite_eq_right (mt beq_iff_eq.mp ne), UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_mod,
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat, get (i / 2) (by omega)]
  have lim : i % 2 * (2 ^ m / 2) < 2 ^ 64 := by
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> simp [h]
    omega
  rw [Nat.mod_eq_of_lt lim, ← Exact.bitrev_half]
  exact Nat.mod_eq_of_lt (lt_trans (Exact.bitrev_lt m i) (by omega))

theorem permutation_get (dst : Array UInt64) {m : ℕ} (hm : m < 62) (hd : 2 ^ m ≤ dst.size) :
    let n := UInt64.ofNat (2 ^ m)
    (permutation n dst).size = dst.size ∧
    ∀ i < 2 ^ m, (permutation n dst)[i]! = reverse (UInt64.ofNat m) (UInt64.ofNat i) := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  let n := UInt64.ofNat (2 ^ m)
  have hn : n.toNat = 2 ^ m := toNat_ofNat_lt (by omega)
  let step := fun (i : UInt64) (out : Array UInt64) =>
    out.set! i.toNat (if i == 0 then 0 else out[(i / 2).toNat]! / 2 + i % 2 * (n / 2))
  let P := fun (i : ℕ) (out : Array UInt64) =>
    out.size = dst.size ∧ ∀ j < i, out[j]!.toNat = Exact.bitrev m j
  have init : P 0 dst := ⟨rfl, by simp⟩
  have h := loop_induction (n := n) (f := step) P init (by
    intro i out hi ih
    rw [hn] at hi
    refine ⟨by simp [step, ih.1], ?_⟩
    intro j hj
    simp only [step, toNat_ofNat_lt (k := i) (by omega)]
    rw [get_set _ _ _ _ (by rw [ih.1]; omega)]
    by_cases he : j = i
    · rw [ite_eq_left he, he]
      simpa only [n, UInt64.toNat_div, toNat_ofNat_lt (k := i) (by omega)] using
        next_rev hm hi out ih.2
    rw [ite_eq_right he, ih.2 _ (by omega)])
  rw [hn] at h
  refine ⟨h.1, fun i hi => UInt64.toNat.inj ?_⟩
  rw [reverse_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega),
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  exact h.2 i hi

#print axioms permutation_get

end Partition

end Library.Numerics.Fourier.Fft
