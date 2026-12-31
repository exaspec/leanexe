module

public import Library.Numerics.Fourier.Fft.Backward

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Rectangle

theorem block_left {xs : Array Float} (ys : Array Float) {n a i : ℕ}
    (size : xs.size = 2*n*a) (hi : i < a) :
    blockOf (xs ++ ys) n i = blockOf xs n i := by
  apply array_ext_get
  · rw [blockOf_size, blockOf_size]
  · intro j hj
    rw [blockOf_size] at hj
    have le := Nat.mul_le_mul_left (2*n) hi
    rw [Nat.mul_succ] at le
    have h : 2*n*i+j < xs.size := by omega
    rw [blockOf_get _ _ _ _ hj, blockOf_get _ _ _ _ hj,
      getElem!_pos (xs ++ ys) _ (by simp; omega), getElem!_pos xs _ h, Array.getElem_append_left h]

theorem block_right {xs ys : Array Float} {n a b i : ℕ}
    (left : xs.size = 2*n*a) (right : ys.size = 2*n*b) (hi : i < b) :
    blockOf (xs ++ ys) n (a+i) = blockOf ys n i := by
  apply array_ext_get
  · rw [blockOf_size, blockOf_size]
  · intro j hj
    rw [blockOf_size] at hj
    have le := Nat.mul_le_mul_left (2*n) hi
    rw [Nat.mul_succ] at le
    have h : 2*n*i+j < ys.size := by omega
    rw [blockOf_get _ _ _ _ hj, blockOf_get _ _ _ _ hj, Nat.mul_add, ← left, Nat.add_assoc,
      getElem!_pos (xs ++ ys) _ (by simp; omega), getElem!_pos ys _ h,
      Array.getElem_append_right (by omega)]
    simp

theorem blocks_ext {xs ys : Array Float} {n a : ℕ} (hn : 0 < n)
    (left : xs.size = 2*n*a) (right : ys.size = 2*n*a)
    (eq : ∀ i < a, blockOf xs n i = blockOf ys n i) : xs = ys := by
  apply array_ext_get _ _ (left.trans right.symm)
  intro j hj
  have pos : 0 < 2*n := by omega
  have hi : j / (2*n) < a := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm a]; omega)
  have r := Nat.mod_lt j pos
  have h := congrArg (fun z : Array Float => z[j % (2*n)]!) (eq _ hi)
  rwa [blockOf_get _ _ _ _ r, blockOf_get _ _ _ _ r, Nat.div_add_mod] at h

theorem chunks {xs ys : Array Float} {m a b : ℕ} (sx : xs.size = 2 * 2^m * a)
    (sy : ys.size = 2 * 2^m * b) (limit : xs.size + ys.size < 2^62) :
    accepted (xs ++ ys) m (a+b) ↔ accepted xs m a ∧ accepted ys m b := by
  have sz : (xs ++ ys).size = 2 * 2^m * (a+b) := by rw [Array.size_append, sx, sy, Nat.mul_add]
  rw [accepted_iff sz (by rw [Array.size_append]; exact limit), accepted_iff sx (by omega),
    accepted_iff sy (by omega)]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [block_left ys sx hi] using h i (by omega)
    · intro i hi
      simpa only [block_right sx sy hi] using h (a+i) (by omega)
  · rintro ⟨x, y⟩ i hi
    by_cases h : i < a
    · rw [block_left ys sx h]
      exact x _ h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [block_right sx sy (by omega)]
      exact y _ (by omega)

#print axioms chunks

end Library.Numerics.Fourier.Fft.Rectangle
