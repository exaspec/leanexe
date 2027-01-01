module

public import Library.Numerics.Fourier.Fft.Propagation
public import Library.Numerics.Fourier.Fft.BatchMaster
public import Library.Numerics.Fourier.Fft.Extended.Algorithms

@[expose] public section

/-! Apply a batched transform to the rows and then to the columns.  The second transpose
restores row-major order.  Both transposes have the size of their input, so rejection by
either batch gives an empty final result. -/

namespace Library.Numerics.Fourier.Fft.Rectangle

open LeanExe.Dialect

theorem bounded {h w i j e : ℕ} (hi : i < h) (hj : j < w) (he : e < 2) :
    2 * w * i + (2 * j + e) < 2 * w * h := by
  have h := Nat.mul_le_mul_left (2*w) hi
  rw [Nat.mul_succ] at h
  omega

theorem size {xs : Array Float} (hs : xs.size < 2 ^ 64) (h w : UInt64) :
    (transpose h w xs).size = xs.size := by
  rw [transpose, build_size, size_toUInt64 xs hs]

theorem source_index {h w i j e : ℕ} (hs : 2 * w * h < 2 ^ 64)
    (hi : i < h) (hj : j < w) (he : e < 2) :
    let k := UInt64.ofNat (2 * h * j + (2 * i + e))
    let row := k / 2 % UInt64.ofNat h
    let col := k / 2 / UInt64.ofNat h
    (2 * UInt64.ofNat w * row + (2 * col + k % 2)).toNat = 2 * w * i + (2 * j + e) := by
  let k := 2 * h * j + (2 * i + e)
  have lt : k < 2 * w * h := by rw [mul_right_comm]; exact bounded hj hi he
  have hw : 2 * w ≤ 2 * w * h := Nat.le_mul_of_pos_right _ (by omega)
  have hh : 2 * h ≤ 2 * w * h := by
    rw [mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hq : k / 2 = h * j + i := by unfold k; rw [mul_assoc]; omega
  have hr : k % 2 = e := by unfold k; rw [mul_assoc]; omega
  have hm : (h * j + i) % h = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hd : (h * j + i) / h = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have add := bounded hi hj he
  change (2 * UInt64.ofNat w * (UInt64.ofNat k / 2 % UInt64.ofNat h) +
    (2 * (UInt64.ofNat k / 2 / UInt64.ofNat h) + UInt64.ofNat k % 2)).toNat = _
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div,
    toNat_ofNat_lt (k := k) (by omega), toNat_ofNat_lt (k := h) (by omega),
    toNat_ofNat_lt (k := w) (by omega), UInt64.reduceToNat, hq, hr, hm, hd]
  rw [Nat.mod_eq_of_lt (show 2 * w < 2 ^ 64 by omega)]
  omega

theorem get {xs : Array Float} {h w : ℕ} (sz : xs.size = 2 * w * h)
    (hs : xs.size < 2 ^ 64) {i j e : ℕ} (hi : i < h) (hj : j < w) (he : e < 2) :
    (transpose (UInt64.ofNat h) (UInt64.ofNat w) xs)[2 * h * j + (2 * i + e)]! =
      xs[2 * w * i + (2 * j + e)]! := by
  let k := 2 * h * j + (2 * i + e)
  have lt : k < xs.size := by rw [sz, mul_right_comm]; exact bounded hj hi he
  have fit : 2 * w * h < 2 ^ 64 := sz ▸ hs
  rw [transpose, build_get (m := k) (by rw [size_toUInt64 xs hs]; exact lt)]
  exact congrArg (fun m : ℕ => xs[m]!) (source_index fit hi hj he)

def accepted (xs : Array Float) (m b : ℕ) : Prop :=
  ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true

theorem accepted_of_result {xs : Array Float} {m b : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62)
    (ne : fftBatch (UInt64.ofNat (2 ^ m)) xs ≠ #[]) : accepted xs m b := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  obtain ⟨m', b', e, e', _, ok⟩ := fftBatchWith_nonempty _ _ _ _ hs ne
  rw [toNat_ofNat_lt (by omega)] at e
  have : m = m' := Nat.pow_right_injective le_rfl e
  subst m'
  have : b = b' := Nat.eq_of_mul_eq_mul_left (by positivity) (sz.symm.trans e')
  subst b'
  exact ok

theorem single_ok {xs : Array Float} {m b : ℕ}
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62)
    (ok : accepted xs m b) {c : ℕ} (hc : c < b) :
    massOk (blockOf xs (2 ^ m) c) 0 (blockOf xs (2 ^ m) c).size.toUInt64 = true := by
  have h := Nat.mul_le_mul_left (2 * 2 ^ m) hc
  rw [Nat.mul_succ] at h
  rw [← massOk_block _ _ _ (by omega)]
  exact ok c hc

theorem column {xs : Array Float} {h m i j : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * h) (hs : xs.size < 2 ^ 62)
    (ok : accepted xs m h) (hi : i < h) (hj : j < 2 ^ m) :
    ∀ c < 2, (blockOf (columns (UInt64.ofNat h) (UInt64.ofNat (2 ^ m)) xs) h j)[2 * i + c]! =
      (fft (blockOf xs (2 ^ m) i))[2*j+c]! := by
  have su := (fftBatch_get xs m h (by omega) sz hs (by omega) ok).1
  intro c hc
  rw [blockOf_get _ _ _ _ (by omega), columns, get (su.trans sz) (by omega) hi hj hc]
  exact fftBatch_eq xs m h (by omega) sz hs ok i hi _ (by omega)

theorem move {xs ys : Array Float} {i j : ℕ} {z : ℂ} {E : ℝ}
    (eq : ∀ c < 2, ys[2 * i + c]! = xs[2 * j + c]!) (h : ApproxAt xs j z E) :
    ApproxAt ys i z E := by
  have r := eq 0 (by decide)
  have t := eq 1 (by decide)
  simp only [add_zero] at r
  constructor
  · rw [r]; exact h.re
  · rw [t]; exact h.im
  · rw [sig, r, t]; exact h.error

theorem batch_empty (n : UInt64) : fftBatch n #[] = #[] :=
  fftBatchWith_reject _ _ _ _ (by decide) (by
    rintro ⟨m, b, _, hb, h, _⟩
    have : 0 < 2 * 2 ^ m * b := by positivity
    rw [← hb] at this
    exact Nat.lt_irrefl 0 this)

theorem transpose_nonempty {h w : UInt64} {xs : Array Float}
    (ne : transpose h w xs ≠ #[]) : xs ≠ #[] := by
  rintro rfl
  exact ne (Array.eq_empty_of_size_eq_zero (size (xs := #[]) (by decide) h w))

open Finset CodeLib.IEEE64

set_option exponentiation.threshold 4096

theorem fits {xs : Array Float} {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) : xs.size < 2 ^ 62 := by
  rw [sz, ← pow_succ', ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem accept_length (xs : Array Float) {n : ℕ} (hn : n ≤ 2^28) (sz : xs.size = 2 * n)
    (fin : ∀ j < n, Finite xs[2 * j]!.toBits ∧ Finite xs[2*j + 1]!.toBits)
    (mass : ∑ j ∈ range n, ‖sig xs j‖ ≤ 2 ^ 998) :
    massOk xs 0 xs.size.toUInt64 = true := by
  have hw : xs.size.toUInt64 = UInt64.ofNat (2 * n) := by rw [sz]
  rw [hw]
  apply massOk_complete xs 0 _ (by omega) (by omega)
  · intro i hi
    rw [zero_add]
    obtain ⟨r, j⟩ := fin (i / 2) (by omega)
    rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with h | h
    · rwa [← h] at r
    · rwa [← h] at j
  · rw [mass_pairs]
    apply le_trans (b := 2 * ∑ j ∈ range n, ‖sig xs j‖)
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [two_mul ‖sig xs i‖, zero_add]
      exact add_le_add (Complex.abs_re_le_norm (sig xs i)) (Complex.abs_im_le_norm (sig xs i))
    · linarith

theorem accepted_length {xs : Array Float} {n : ℕ} (sz : xs.size = 2*n) (hn : n ≤ 2^28)
    (ok : massOk xs 0 xs.size.toUInt64 = true) :
    (∀ v ∈ xs, Finite v.toBits) ∧ ∑ j ∈ range n, ‖sig xs j‖ ≤ 2^1000 := by
  have e : xs.size.toUInt64 = UInt64.ofNat (2*n) := by rw [sz]
  rw [e] at ok
  obtain ⟨hf, hg⟩ := massOk_sound xs 0 (2*n) (by omega) (by omega) ok
  rw [mass_pairs] at hg
  refine ⟨forall_mem_of_get _ (by rw [sz]; exact hf), ?_⟩
  apply le_trans _ hg
  exact sum_le_sum fun j _ => by rw [zero_add]; exact Complex.norm_le_abs_re_add_abs_im _

theorem accept_signal (xs : Array Float) {m : ℕ} (hm : m ≤ 28) (sz : xs.size = 2 * 2 ^ m)
    (fin : ∀ j < 2 ^ m, Finite xs[2 * j]!.toBits ∧ Finite xs[2*j + 1]!.toBits)
    (mass : ∑ j ∈ range (2 ^ m), ‖sig xs j‖ ≤ 2 ^ 998) :
    massOk xs 0 xs.size.toUInt64 = true :=
  accept_length xs (Nat.pow_le_pow_right (by decide) hm) sz fin mass

theorem accept_rows {xs : Array Float} {m b : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62)
    (fin : ∀ i < b, ∀ j < 2 ^ m, Finite (blockOf xs (2 ^ m) i)[2 * j]!.toBits ∧
      Finite (blockOf xs (2 ^ m) i)[2*j + 1]!.toBits)
    (mass : ∀ i < b, ∑ j ∈ range (2 ^ m), ‖sig (blockOf xs (2 ^ m) i) j‖ ≤ 2 ^ 998) :
    accepted xs m b := by
  intro i hi
  have h := Nat.mul_le_mul_left (2 * 2 ^ m) hi
  rw [Nat.mul_succ] at h
  rw [massOk_block _ _ _ (by omega)]
  exact accept_signal _ hm (blockOf_size _ _ _) (fin i hi) (mass i hi)

/-- A bound on the original samples sufficient for both passes to accept. -/
theorem complete (xs : Array Float) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) (fin : ∀ v ∈ xs, Finite v.toBits)
    (bound : ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b),
      ‖sig (blockOf xs (2 ^ b) i) j‖ ≤ 2 ^ 997) :
    (both (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs).size = xs.size := by
  let h := UInt64.ofNat (2 ^ a)
  let w := UInt64.ofNat (2 ^ b)
  let rows := blockOf xs (2 ^ b)
  let u := fftBatch w xs
  let y := columns h w xs
  let z := fftBatch h y
  have hs := fits ha hb sz
  have row : accepted xs b (2 ^ a) := by
    apply accept_rows hb sz hs
    · intro i _ j hj
      rw [blockOf_get _ _ _ _ (by omega), blockOf_get _ _ _ _ (by omega)]
      exact ⟨Reductions.Binary64.finite_get _ fin _, Reductions.Binary64.finite_get _ fin _⟩
    · intro i hi
      exact (single_le_sum (f := fun i => ∑ j ∈ range (2 ^ b), ‖sig (rows i) j‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_range.mpr hi)).trans
        (bound.trans (by norm_num))
  have su : u.size = xs.size := (fftBatch_get xs b _ (by omega) sz hs (by positivity) row).1
  have sy : y.size = xs.size := (size (xs := u) (by omega) h w).trans su
  have sy' : y.size = 2 * 2 ^ a * 2 ^ b := by rw [sy, sz, mul_right_comm]
  have result : ∀ j < 2 ^ b, ∀ i < 2 ^ a,
      ApproxAt (blockOf y (2 ^ a) j) i (Exact.fft b (sig (rows i)) j) (radius (rows i) b) := by
    intro j hj i hi
    exact move (column hb sz hs row hi hj)
      (fft_radius (rows i) b (blockOf_size _ _ _) hb (single_ok sz hs row hi) j hj)
  have col : accepted y a (2 ^ b) := by
    apply accept_rows ha sy' (by omega)
    · intro j hj i hi
      exact ⟨(result j hj i hi).re, (result j hj i hi).im⟩
    · intro j hj
      have upper : (∑ i ∈ range (2 ^ a), ‖sig (blockOf y (2 ^ a) j) i‖) ≤
          ∑ i ∈ range (2 ^ a),
            ((∑ k ∈ range (2 ^ b), ‖sig (rows i) k‖) + radius (rows i) b) :=
        sum_le_sum fun i hi => (result j hj i (mem_range.mp hi)).norm_le.trans
          (add_le_add_left (Exact.fft_norm _ _ _ hj) _)
      apply upper.trans
      rw [sum_add_distrib]
      refine (add_le_add bound ?_).trans (show (2:ℝ)^997 + 2^997 ≤ 2^998 by norm_num)
      simp only [radius, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      push_cast
      have h1 : (b:ℝ) * (36 / 2 ^ 53) ≤ 1 / 2 := by
        have : (b:ℝ) ≤ 28 := by exact_mod_cast hb
        linarith
      have h2 : (2:ℝ) ^ a * (2 ^ b / 2 ^ 1072) ≤ 1 := by
        rw [← mul_div_assoc, ← pow_add, div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 := mul_le_mul h1 bound (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      unfold rows
      linarith
  have sz' : z.size = y.size := (fftBatch_get y a _ (by omega) sy' (by omega) (by positivity) col).1
  exact (size (xs := z) (by omega) w h).trans (sz'.trans sy)

/-- The complex error at every output position of a nonempty result. -/
theorem pass (xs : Array Float) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a)
    (ne : both (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs ≠ #[]) :
    let out := both (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs
    let rows := blockOf xs (2 ^ b)
    out.size = xs.size ∧ ∀ p < 2 ^ a, ∀ q < 2 ^ b,
      ApproxAt (blockOf out (2 ^ b) p) q (Exact.fft2 a b (fun i => sig (rows i)) p q)
        (rectangleRadius a b rows) := by
  let h := UInt64.ofNat (2 ^ a)
  let w := UInt64.ofNat (2 ^ b)
  let u := fftBatch w xs
  let y := columns h w xs
  let z := fftBatch h y
  have hs := fits ha hb sz
  have nz : z ≠ #[] := transpose_nonempty ne
  have ny : y ≠ #[] := by
    intro bad
    apply nz
    rw [show z = fftBatch h y from rfl, bad, batch_empty]
  have nu : u ≠ #[] := transpose_nonempty ny
  have row := accepted_of_result hb sz hs nu
  have su : u.size = xs.size := (fftBatch_get xs b _ (by omega) sz hs (by positivity) row).1
  have sy : y.size = xs.size := (size (xs := u) (by omega) h w).trans su
  have sy' : y.size = 2 * 2 ^ a * 2 ^ b := by rw [sy, sz, mul_right_comm]
  have col := accepted_of_result ha sy' (by omega) nz
  have sz' : z.size = y.size := (fftBatch_get y a _ (by omega) sy' (by omega) (by positivity) col).1
  have endSize := (size (xs := z) (by omega) w h).trans (sz'.trans sy)
  refine ⟨endSize, ?_⟩
  intro p hp q hq
  have layout : ∀ i < 2 ^ a, sig (blockOf y (2 ^ a) q) i = sig (fft (blockOf xs (2 ^ b) i)) q := by
    intro i hi
    have eq := column hb sz hs row hi hq
    have r := eq 0 (by decide)
    simp only [add_zero] at r
    rw [sig, sig, r, eq _ (show 1 < 2 by decide)]
  have out := fft2_input_error a b ha hb (blockOf xs (2 ^ b)) (blockOf y (2 ^ a) q)
    (fun _ _ => blockOf_size _ _ _) (fun _ hi => single_ok sz hs row hi)
    (blockOf_size _ _ _) (single_ok sy' (by omega) col hq) p q hp hq layout
  exact move (column ha sy' (sy.trans_lt hs) col hq hp) out

#print axioms complete
#print axioms pass

#print axioms get

end Library.Numerics.Fourier.Fft.Rectangle
