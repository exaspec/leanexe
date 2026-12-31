module

public import Library.Numerics.Fourier.Fft.Convolution
public import Library.Numerics.Fourier.Fft.Pairs

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Bluestein

open LeanExe.Dialect

/-- The smallest radix-2 length accommodating the positive and negative lags. -/
def padding (n : UInt64) : UInt64 := (1 : UInt64) <<< levels (2 * n - 1)

theorem levels_eq (n : UInt64) (hn : n.toNat ≤ 2 ^ 28) :
    levels n = UInt64.ofNat (Nat.clog 2 n.toNat) := by
  have hm := Nat.clog_le_of_le_pow hn
  rw [← levels_pow _ (by omega)]
  unfold levels
  apply loop_congr
  intro k hk acc
  change k < 64 at hk
  rw [one_shiftLeft k hk]
  have h : UInt64.ofNat (2 ^ k) < n ↔ UInt64.ofNat (2 ^ k) < UInt64.ofNat (2 ^ Nat.clog 2 n.toNat) := by
    have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    have hq : 2 ^ Nat.clog 2 n.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_ofNat_lt hp, toNat_ofNat_lt hq,
      Nat.pow_lt_pow_iff_right (by decide), Nat.lt_clog_iff_pow_lt (by decide)]
  simp only [h]

theorem pad {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27) :
    let m := Nat.clog 2 (2 * n - 1)
    padding (UInt64.ofNat n) = UInt64.ofNat (2 ^ m) ∧ m ≤ 28 ∧ 2 * n - 1 ≤ 2 ^ m := by
  have hs' : 2 * n - 1 ≤ 2 ^ 28 := by omega
  have h : (2 * UInt64.ofNat n - 1).toNat = 2 * n - 1 := by
    have dn : (2 * UInt64.ofNat n).toNat = 2 * n := by
      rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
      exact Nat.mod_eq_of_lt (by change 2 * n < 2 ^ 64; omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, dn]; change 1 ≤ 2*n; omega), dn]
    rfl
  have hm := Nat.clog_le_of_le_pow hs'
  dsimp only
  rw [padding, levels_eq _ (by omega), h, one_shiftLeft _ (by omega)]
  exact ⟨rfl, hm, Nat.le_pow_clog (by decide) _⟩

/-- The first `n` phases multiply the input and output.  The full array is the
conjugate of the convolution kernel. -/
def phases (inv half : Array UInt64) (n N : UInt64) : Array Float :=
  buildPairs N fun i =>
    let j := if i < n then i else N - i
    Phase.turn inv half (2 * n) (j * j)

@[inline] def readPair (xs : Array Float) (i : UInt64) : Float × Float :=
  (xs[(2 * i).toNat]!, xs[(2 * i + 1).toNat]!)

def premultiply (n N : UInt64) (xs p : Array Float) : Array Float :=
  buildPairs N fun i =>
    if i < n then complexProduct (readPair xs i) (readPair p i) else (0.0, 0.0)

/-- The frequency product and the final multiplication use the same conjugation. -/
def multiply (n : UInt64) (xs p : Array Float) : Array Float :=
  buildPairs n fun i =>
    let a := readPair xs i
    complexProduct (a.1, -a.2) (readPair p i)

def run (inv half : Array UInt64) (xs : Array Float) (n N : UInt64) : Array Float :=
  let p := phases inv half n N
  let u := fftWith inv half (premultiply n N xs p)
  if u.size.toUInt64 == 0 then #[]
  else
    let v := ifftWith inv half p
    let w := fftWith inv half (multiply N u v)
    if w.size.toUInt64 == 0 then #[] else multiply n w p

def transform (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  if xs.size.toUInt64 == 2 * n && 0 < n && n ≤ 134217728 && massOk xs 0 xs.size.toUInt64 then
    run Float64.Trig.invPi Float64.Trig.halfPi xs n (padding n)
  else #[]

#print axioms pad

end Library.Numerics.Fourier.Fft.Bluestein
