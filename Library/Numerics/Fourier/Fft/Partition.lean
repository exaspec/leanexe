module

public import Library.Numerics.Fourier.Fft.Schedule

@[expose] public section

/-! Each butterfly reads the preceding stage and writes four scalar positions in the other
buffer.  The two low indices select the sum or difference and the real or imaginary component. -/

namespace Library.Numerics.Fourier.Fft.Partition

def slot (s b k e c : ℕ) := 2 * ((2 * b + e) * 2 ^ s + k) + c

def worker (s b k : ℕ) := b * 2 ^ s + k

private theorem decode (a b h : ℕ) (hb : b < h) :
    (a * h + b) / h = a ∧ (a * h + b) % h = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb, zero_add]
  exact ⟨rfl, rfl⟩

theorem worker_lt {d s b k : ℕ} (hb : b < 2 ^ d) (hk : k < 2 ^ s) :
    worker s b k < 2 ^ (d + s) := by
  rw [worker, pow_add]
  have := Nat.mul_le_mul_right (2 ^ s) hb
  rw [Nat.succ_mul] at this
  omega

theorem worker_unique {s b k b' k' : ℕ} (hk : k < 2 ^ s) (hk' : k' < 2 ^ s)
    (hw : worker s b' k' = worker s b k) : b' = b ∧ k' = k := by
  obtain ⟨p, q⟩ := decode b' k' _ hk'
  unfold worker at hw
  rw [hw, (decode _ _ _ hk).1] at p
  rw [hw, (decode _ _ _ hk).2] at q
  exact ⟨p.symm, q.symm⟩

theorem bounded {d s b k e c : ℕ} (hb : b < 2 ^ d) (hk : k < 2 ^ s)
    (he : e < 2) (hc : c < 2) : slot s b k e c < 2 * 2 ^ (d + s + 1) := by
  have h : 2 * b + e < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have hw := worker_lt h hk
  rw [show d + 1 + s = d + s + 1 by omega, worker] at hw
  unfold slot
  omega

theorem disjoint {s b k e c b' k' e' c' : ℕ} (hk : k < 2 ^ s) (he : e < 2) (hc : c < 2)
    (hk' : k' < 2 ^ s) (he' : e' < 2) (hc' : c' < 2)
    (same : slot s b k e c = slot s b' k' e' c') :
    b = b' ∧ k = k' ∧ e = e' ∧ c = c' := by
  unfold slot at same
  have h : (2 * b + e) * 2 ^ s + k = (2 * b' + e') * 2 ^ s + k' := by omega
  obtain ⟨p, q⟩ := decode (2 * b + e) k _ hk
  rw [h, (decode _ _ _ hk').1] at p
  rw [h, (decode _ _ _ hk').2] at q
  omega

theorem cover {d s i : ℕ} (hi : i < 2 * 2 ^ (d + s + 1)) :
    ∃ b < 2 ^ d, ∃ k < 2 ^ s, ∃ e < 2, ∃ c < 2, i = slot s b k e c := by
  have ha : i / 2 / 2 ^ s < 2 * 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ, pow_add] at hi
    rw [Nat.mul_assoc]
    omega
  refine ⟨i / 2 / 2 ^ s / 2, by omega, i / 2 % 2 ^ s, Nat.mod_lt _ (by positivity),
    i / 2 / 2 ^ s % 2, by omega, i % 2, by omega, ?_⟩
  unfold slot
  rw [Nat.div_add_mod, mul_comm (i / 2 / 2 ^ s), Nat.div_add_mod, Nat.div_add_mod]

theorem position {d s b k e : ℕ} (hb : b < 2 ^ d) (hk : k < 2 ^ s) (he : e < 2) :
    (2 * b + e) * 2 ^ s + k < 2 ^ (d + s + 1) := by
  have h := bounded hb hk he (show 0 < 2 by decide)
  unfold slot at h
  omega

/-- The two scalar outputs of one side of a butterfly match the existing binary64 stage,
including the order of both products in the imaginary part. -/
theorem coordinates (tw : Array (Float × Float)) (cur : Array Float)
    {d s b k e : ℕ} (hm : d + s + 1 < 62) (hb : b < 2 ^ d) (hk : k < 2 ^ s) (he : e < 2) :
    let a := cur[slot s b k 0 0]!
    let b₀ := cur[slot s b k 0 1]!
    let x := cur[slot s b k 1 0]!
    let y := cur[slot s b k 1 1]!
    let t := tw[k * 2 ^ d]!
    let r := x * t.1 + y * t.2
    let i := y * t.1 - x * t.2
    let f := entry tw (UInt64.ofNat (2 ^ (d + s + 1))) (UInt64.ofNat s) cur
    f (UInt64.ofNat (slot s b k e 0)) = (if e = 0 then a + r else a - r) ∧
    f (UInt64.ofNat (slot s b k e 1)) = (if e = 0 then b₀ + i else b₀ - i) :=
  entry_block tw cur d s b k e hm hk he (position hb hk he)

#print axioms bounded
#print axioms disjoint
#print axioms cover
#print axioms coordinates

end Library.Numerics.Fourier.Fft.Partition
