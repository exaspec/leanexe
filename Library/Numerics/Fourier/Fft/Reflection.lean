module

public import Library.Numerics.Fourier.Fft.GeneralInverse
public import Library.Numerics.Fourier.Fft.Normalize

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open LeanExe.ProofKit.F64Approx LeanExe.Dialect

set_option exponentiation.threshold 4096

namespace Reflection

open Exact (reflected reflected_lt)

@[inline] def put (xs : Array Float) (i : UInt64) (a b : Float) :=
  let xs := xs.set! (2 * i).toNat a
  xs.set! (2 * i + 1).toNat b

@[inline] def swap (xs : Array Float) (i j : UInt64) (d : Float) :=
  let a := xs[(2 * i).toNat]! / d
  let b := xs[(2 * i + 1).toNat]! / d
  if i == j then put xs i a b else
    let u := xs[(2 * j).toNat]! / d
    let v := xs[(2 * j + 1).toNat]! / d
    put (put xs i u v) j a b

/-- Exchange each pair of reflected bins once and scale both by the length. -/
def normalize (xs : Array Float) :=
  let n := xs.size.toUInt64 / 2
  if n == 0 then xs else
    let d := n.toFloat
    LeanExe.loop (n / 2 + 1) xs fun i out =>
      swap out i (if i == 0 then 0 else n - i) d

def pair (xs : Array Float) (k : ℕ) := (xs[2*k]!, xs[2*k+1]!)

def divide (x : Float × Float) (d : Float) := (x.1 / d, x.2 / d)

private theorem indices {k : ℕ} (hk : k < 2 ^ 62) :
    (2 * UInt64.ofNat k).toNat = 2*k ∧ (2 * UInt64.ofNat k + 1).toNat = 2*k+1 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat,
    toNat_ofNat_lt (by omega : k < 2 ^ 64)]
  omega

private theorem put_get {xs : Array Float} {i : ℕ} (k : ℕ) (a b : Float)
    (hi : i < 2 ^ 62) (lt : 2*i+1 < xs.size) :
    pair (put xs (UInt64.ofNat i) a b) k = if k = i then (a,b) else pair xs k := by
  obtain ⟨p, q⟩ := indices hi
  simp only [pair, put, p, q]
  rw [get_set _ _ _ _ (by simpa using lt), get_set _ _ _ _ (by omega),
    get_set _ _ _ _ (by simpa using lt), get_set _ _ _ _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem swap_get {xs : Array Float} {n i j : ℕ} (size : xs.size = 2*n) (bound : n < 2 ^ 62)
    (hi : i < n) (hj : j < n) (k : ℕ) (d : Float) :
    pair (swap xs (UInt64.ofNat i) (UInt64.ofNat j) d) k =
      if k = i then divide (pair xs j) d else if k = j then divide (pair xs i) d
      else pair xs k := by
  obtain ⟨a, b⟩ := indices (hi.trans bound)
  obtain ⟨u, v⟩ := indices (hj.trans bound)
  have eq : (UInt64.ofNat i == UInt64.ofNat j) = true ↔ i = j := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  simp only [swap, eq, a, b, u, v]
  split
  · subst j
    rw [put_get _ _ _ (hi.trans bound) (by omega)]
    split <;> simp [*, divide, pair]
  · rw [put_get _ _ _ (hj.trans bound) (by simp [put]; omega),
      put_get _ _ _ (hi.trans bound) (by omega)]
    split_ifs <;> first | rfl | omega

private theorem step {xs : Array Float} {n i : ℕ} (size : xs.size = 2*n) (bound : n < 2 ^ 62)
    (hn : 0 < n) (hi : i ≤ n / 2) (k : ℕ) (hk : k < n) (d : Float) :
    let j := if UInt64.ofNat i == 0 then 0 else UInt64.ofNat n - UInt64.ofNat i
    pair (swap xs (UInt64.ofNat i) j d) k = if min k (reflected n k) = i
      then divide (pair xs (reflected n k)) d else pair xs k := by
  have lift : (if UInt64.ofNat i == 0 then 0 else UInt64.ofNat n - UInt64.ofNat i) =
      UInt64.ofNat (reflected n i) := by
    have eq : (UInt64.ofNat i == 0) = true ↔ i = 0 := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, toNat_ofNat_lt (by omega)]; rfl
    simp only [eq, reflected]
    split
    · rfl
    · rw [UInt64.ofNat_sub (by omega)]
  dsimp only
  rw [lift, swap_get size bound (by omega) (reflected_lt (by omega))]
  unfold reflected
  split_ifs <;> first | rfl | omega | (congr 3; omega)

theorem normalize_get {xs : Array Float} {n : ℕ} (size : xs.size = 2*n) (hn : 0 < n)
    (bound : n < 2 ^ 62) :
    (normalize xs).size = 2*n ∧ ∀ k < n, pair (normalize xs) k =
      divide (pair xs (reflected n k)) (UInt64.ofNat n).toFloat := by
  let u := UInt64.ofNat n
  have hu : u.toNat = n := toNat_ofNat_lt (by omega)
  have hsize : xs.size.toUInt64 / 2 = u := by
    apply UInt64.toNat.inj
    rw [half_size _ (by omega), size, hu, Nat.mul_div_cancel_left _ (by decide)]
  have ne : (u == 0) ≠ true := by
    rw [ne_eq, beq_iff_eq, ← UInt64.toNat_inj, hu]
    exact hn.ne'
  have count : (u/2+1).toNat = n/2+1 := by
    rw [UInt64.toNat_add, UInt64.toNat_div, hu]
    simp only [UInt64.reduceToNat]
    omega
  let P := fun (i : ℕ) (out : Array Float) => out.size = 2*n ∧ ∀ k < n,
    pair out k = if min k (reflected n k) < i
      then divide (pair xs (reflected n k)) u.toFloat else pair xs k
  let f := fun (i : UInt64) (out : Array Float) =>
    swap out i (if i == 0 then 0 else u - i) u.toFloat
  have start : P 0 xs := ⟨size, by simp⟩
  have next : ∀ i out, i < (u/2+1).toNat → P i out → P (i+1) (f (UInt64.ofNat i) out) := by
    rintro i out hi ⟨sz, ih⟩
    rw [count] at hi
    refine ⟨by unfold f swap; split_ifs <;> simp [put, sz], fun k hk => ?_⟩
    unfold f
    rw [step sz bound hn (by omega) _ hk]
    have rev : reflected n (reflected n k) = k := by
      unfold reflected; split_ifs <;> omega
    split
    · rw [ih _ (reflected_lt hk), rev, min_comm (reflected n k), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · rw [ih k hk]
      split_ifs <;> first | rfl | omega
  obtain ⟨sz, out⟩ := loop_induction (n := u/2+1) (f := f) P start next
  rw [count] at out
  rw [normalize, hsize, ite_eq_right ne]
  refine ⟨sz, fun k hk => ?_⟩
  exact (out k hk).trans (ite_eq_left (by unfold reflected; split <;> omega))

theorem normalize_result {xs : Array Float} {n : ℕ} {x : ℕ → ℂ} {M E : ℝ}
    (hn : 0 < n) (cap : n ≤ 2 ^ 27) (safe : M + E ≤ 2 ^ 1002)
    (h : Uniform xs n (Exact.transform n x) M E) :
    Uniform (normalize xs) n (Exact.inverseTransform n x) (M / n) (normalizationError n M E) := by
  obtain ⟨size, get⟩ := normalize_get h.size hn (by omega)
  refine ⟨size, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Exact.inverse_reflected _ hk, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (h.norm _ (reflected_lt hk)) (by positivity)
  · have e : FApprox (UInt64.ofNat n).toFloat n 0 := by
      have w : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
      have q := Reductions.Binary64.toFloat_exact (UInt64.ofNat n) (by rw [w]; omega)
      rwa [w] at q
    have hw := reflected_lt hk
    have approx : PairApprox (pair (normalize xs) k) (Exact.inverseTransform n x k)
        (normalizationError n M E) := by
      rw [get k hk, Exact.inverse_reflected _ hk, ← Complex.ofReal_natCast]
      exact (h.approx _ hw).pair.divide (h.norm _ hw) safe e (by exact_mod_cast hn)
    exact ⟨approx.1, approx.2.1, approx.2.2⟩

#print axioms normalize_result
#print axioms swap_get
#print axioms normalize_get

end Reflection

end Library.Numerics.Fourier.Fft
