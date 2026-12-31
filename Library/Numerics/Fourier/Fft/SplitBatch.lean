module

public import Library.Numerics.Fourier.Fft.Chunks

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Rectangle

def transform (back : Bool) (m : ℕ) (xs : Array Float) : Array Float :=
  let n := UInt64.ofNat (2^m)
  if back then ifftBatch n xs else fftBatch n xs

/-- An empty output from any worker rejects the whole batch. -/
def combine (xs ys : Array Float) : Array Float :=
  if xs.size = 0 ∨ ys.size = 0 then #[] else xs ++ ys

theorem combine_assoc (xs ys zs : Array Float) :
    combine (combine xs ys) zs = combine xs (combine ys zs) := by
  by_cases x : xs.size = 0 <;> by_cases y : ys.size = 0 <;> by_cases z : zs.size = 0 <;>
    simp [combine, x, y, z, Array.append_assoc]

theorem transformed {xs : Array Float} {m a : ℕ} (back : Bool)
    (hm : m ≤ 28) (sx : xs.size = 2 * 2^m * a) (fit : xs.size < 2^62)
    (ha : 0 < a) (ok : accepted xs m a) :
    (transform back m xs).size = xs.size ∧
      ∀ i < a, blockOf (transform back m xs) (2^m) i =
        (if back then ifft else fft) (blockOf xs (2^m) i) := by
  cases back
  · exact ⟨(fftBatch_get _ _ _ (by omega) sx fit ha ok).1, forward_block hm sx fit ok⟩
  · exact ⟨(ifftBatch_get _ _ _ (by omega) sx fit ha ok).1, inverse_block hm sx fit ok⟩

theorem empty_of_rejected {xs : Array Float} {m a : ℕ} (back : Bool)
    (hm : m ≤ 28) (sx : xs.size = 2 * 2^m * a) (fit : xs.size < 2^62)
    (no : ¬accepted xs m a) : transform back m xs = #[] := by
  by_contra ne
  cases back
  · exact no (accepted_of_result hm sx fit ne)
  · exact no (inverse_accepted hm sx fit ne)

/-- Independent calls on two nonempty groups of rows give the same floats
and the same rejection behavior as one call on their concatenation. -/
theorem split_batch {xs ys : Array Float} {m a b : ℕ} (back : Bool) (hm : m ≤ 28)
    (sx : xs.size = 2 * 2^m * a) (sy : ys.size = 2 * 2^m * b)
    (ha : 0 < a) (hb : 0 < b) (limit : xs.size + ys.size < 2^62) :
    transform back m (xs ++ ys) = combine (transform back m xs) (transform back m ys) := by
  have sz : (xs ++ ys).size = 2 * 2^m * (a+b) := by rw [Array.size_append, sx, sy, Nat.mul_add]
  have fit : (xs ++ ys).size < 2^62 := by rwa [Array.size_append]
  by_cases ok : accepted (xs ++ ys) m (a+b)
  · obtain ⟨l, r⟩ := (chunks sx sy limit).mp ok
    obtain ⟨lx, px⟩ := transformed back hm sx (by omega) ha l
    obtain ⟨ly, py⟩ := transformed back hm sy (by omega) hb r
    obtain ⟨lz, pz⟩ := transformed back hm sz fit (by omega) ok
    have x0 : 0 < xs.size := by rw [sx]; positivity
    have y0 : 0 < ys.size := by rw [sy]; positivity
    rw [combine, ite_eq_right (by omega)]
    apply blocks_ext (by positivity) (lz.trans sz) (by rw [Array.size_append, lx, ly, sx, sy, Nat.mul_add])
    intro i hi
    rw [pz i hi]
    by_cases h : i < a
    · rw [block_left ys sx h, block_left _ (lx.trans sx) h, px _ h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have hj : j < b := by omega
      rw [block_right sx sy hj, block_right (lx.trans sx) (ly.trans sy) hj, py _ hj]
  · rw [empty_of_rejected back hm sz fit ok, combine, ite_eq_left]
    by_cases h : accepted xs m a
    · have g : ¬accepted ys m b := fun t => ok ((chunks sx sy limit).mpr ⟨h,t⟩)
      right
      rw [empty_of_rejected back hm sy (by omega) g]
      rfl
    · left
      rw [empty_of_rejected back hm sx (by omega) h]
      rfl

theorem appended_size (xs : Array Float) (parts : List (Array Float)) :
    xs.size ≤ (parts.foldl (· ++ ·) xs).size := by
  induction parts generalizing xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    apply le_trans _ (ih (xs ++ y))
    rw [Array.size_append]
    omega

/-- The list records input order.  Each call takes its own input array and
can finish before or after any other call. -/
theorem split_many (back : Bool) {m : ℕ} (hm : m ≤ 28)
    (xs : Array Float) (parts : List (Array Float))
    (shape : ∀ z ∈ xs :: parts, ∃ a : ℕ, 0 < a ∧ z.size = 2 * 2^m * a)
    (limit : (parts.foldl (· ++ ·) xs).size < 2^62) :
    transform back m (parts.foldl (· ++ ·) xs) =
      (parts.map (transform back m)).foldl combine (transform back m xs) := by
  induction parts generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    have small := (appended_size (xs ++ y) ys).trans_lt limit
    rw [Array.size_append] at small
    obtain ⟨a, ha, sx⟩ := shape xs (by simp)
    obtain ⟨b, hb, sy⟩ := shape y (by simp)
    have rest : ∀ z ∈ (xs ++ y) :: ys, ∃ k : ℕ, 0 < k ∧ z.size = 2 * 2^m * k := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨a+b, by omega, by rw [Array.size_append, sx, sy, Nat.mul_add]⟩
      · exact shape _ (by simp [h])
    rw [List.foldl_cons, ih _ rest limit, split_batch back hm sx sy ha hb small]
    rfl

#print axioms split_many

#print axioms combine_assoc
#print axioms split_batch

end Library.Numerics.Fourier.Fft.Rectangle
