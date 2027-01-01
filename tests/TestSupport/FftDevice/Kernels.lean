module

public import Library.Numerics.Fourier.Fft.Rectangle
public import Verified.Reflect.Command
public import Verified.WGSL.Compile
public import Verified.PTX.Compile

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Device

open LeanExe.Dialect

def move (h w : UInt64) (xs : Array UInt64) : Array UInt64 :=
  LeanExe.build xs.size.toUInt64 fun i =>
    let row := i / 2 % h
    let col := i / 2 / h
    xs[(2 * w * row + (2 * col + i % 2)).toNat]!

theorem move_get {xs : Array UInt64} {h w : ℕ} (sz : xs.size = 2 * w * h)
    (hs : xs.size < 2 ^ 64) {i j e : ℕ} (hi : i < h) (hj : j < w) (he : e < 2) :
    (move (UInt64.ofNat h) (UInt64.ofNat w) xs)[2 * h * j + (2 * i + e)]! =
      xs[2 * w * i + (2 * j + e)]! := by
  let k := 2 * h * j + (2 * i + e)
  have lt : k < xs.size := by rw [sz, mul_right_comm]; exact Rectangle.bounded hj hi he
  have fit : 2 * w * h < 2 ^ 64 := sz ▸ hs
  rw [move, build_get (m := k) (by rw [size_toUInt64 xs hs]; exact lt)]
  exact congrArg (fun m : ℕ => xs[m]!) (Rectangle.source_index fit hi hj he)

private theorem bits_get (xs : Array Float) (i : ℕ) :
    (xs.map Float.toBits)[i]! = xs[i]!.toBits := by
  by_cases h : i < xs.size
  · rw [getElem!_pos (xs.map Float.toBits) i (by simpa using h), Array.getElem_map, getElem!_pos xs i h]
  · rw [getElem!_neg (xs.map Float.toBits) i (by simpa using h), getElem!_neg xs i h]
    rfl

theorem move_eq (h w : UInt64) (xs : Array Float) :
    move h w (xs.map Float.toBits) = (Rectangle.transpose h w xs).map Float.toBits := by
  apply array_ext_get
  · simp only [move, Rectangle.transpose, build_size, Array.size_map]
  · intro i hi
    rw [move, build_size, Array.size_map] at hi
    rw [bits_get, move, Array.size_map, build_get hi, Rectangle.transpose, build_get hi, bits_get]

def moveScaled (h w scale : UInt64) (xs : Array UInt64) : Array UInt64 :=
  LeanExe.build xs.size.toUInt64 fun i =>
    let q := i / 2
    let col := q * scale / 268435456
    let row := q - h * col
    xs[(2 * w * row + (2 * col + i % 2)).toNat]!

theorem coordinates (h s q : UInt64) (factor : h.toNat * s.toNat = 2 ^ 28)
    (fit : q.toNat < 2 ^ 28) :
    let c := q * s / 268435456
    c = q / h ∧ q - h * c = q % h := by
  have hp : 0 < h.toNat := Nat.pos_of_mul_pos_right (by omega : 0 < h.toNat * s.toNat)
  have sp : 0 < s.toNat := Nat.pos_of_mul_pos_left (by omega : 0 < h.toNat * s.toNat)
  have bound := (Nat.le_mul_of_pos_left s.toNat hp).trans factor.le
  have prod : q.toNat * s.toNat < 2 ^ 64 :=
    (Nat.mul_le_mul fit.le bound).trans_lt (by decide)
  have c : q * s / 268435456 = q / h := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_div, UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt prod]
    change q.toNat * s.toNat / 2 ^ 28 = _
    rw [← factor, Nat.mul_div_mul_right _ _ sp]
  dsimp only
  refine ⟨c, ?_⟩
  rw [c]
  have le : h.toNat * (q.toNat / h.toNat) ≤ q.toNat := Nat.mul_div_le _ _
  have e : (h * (q/h)).toNat = h.toNat * (q.toNat / h.toNat) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt (by omega)]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; exact le), e,
    UInt64.toNat_mod, Nat.mod_eq_sub_mul_div]

theorem scaled_eq (h w s : UInt64) (xs : Array UInt64)
    (factor : h.toNat * s.toNat = 2 ^ 28) (fit : xs.size < 2 ^ 29) :
    moveScaled h w s xs = move h w xs := by
  rw [moveScaled, move]
  apply build_congr
  intro i hi
  rw [size_toUInt64 _ (by omega)] at hi
  have small : (i / 2).toNat < 2 ^ 28 := by
    simp only [UInt64.toNat_div, UInt64.reduceToNat]; omega
  obtain ⟨c, r⟩ := coordinates h s (i / 2) factor small
  dsimp only
  rw [r, c]

theorem power {a : ℕ} (ha : a ≤ 28) :
    (UInt64.ofNat (2^a)).toNat * (UInt64.ofNat (2^(28-a))).toNat = 2^28 := by
  rw [toNat_ofNat_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    toNat_ofNat_lt (Nat.pow_lt_pow_right (by decide) (by omega)), ← pow_add, Nat.add_sub_of_le ha]

verified_compile compiled := [moveScaled]

def web := (Verified.WGSL.compile (e := .word) compiled.moveScaled.func.body).get (by decide +kernel)
def nvidia := (Verified.PTX.compile (e := .word) compiled.moveScaled.func.body).get (by decide +kernel)

def webTranspose : LeanExe.WGSL.Module := web.module
def ptxTranspose : LeanExe.PTX.Module := nvidia.module

#print axioms move_get
#print axioms move_eq
#print axioms scaled_eq
#print axioms compiled.moveScaled.trapFree
#print axioms webTranspose
#print axioms ptxTranspose

end Library.Numerics.Fourier.Fft.Device
