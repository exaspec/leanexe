module

public import Library.Numerics.Fourier.Bridge.Accept

@[expose] public section

/-!
The distance of the bridge's intervals from the exact transform of its input, on valid input of
moderate magnitude, and the relation `BridgeSpec`.  `mulT`, `divT`, and `addT` restate the interval
library's bounds of a product, a quotient by a point, and a sum as `ρ (A B) + 2^-1073`,
`ρ (A/d) + 2^-1073`, and `ρ (A + B) + 2^-1074` with `ρ = (1 + 2^-53)(1 + 2^-52)`.  Through them
`radiusI_tight` bounds the upper end of the radius by `r (1 + 2^-17) + M/2^1060 + 2^-950` for the
real radius `r` and the mass `M`, and `entry_tight` states that the ends of an entry lie within
`(|c| + R)/2^49 + 2^-1070` of `c ∓ R`, for the quotient `c` of the transform's word by `N` and the
upper end `R` of the radius; with `|X_k/N| ≤ M/N` (`wordCoeff_le`) the rounding stays within
`M/(2^40 N)`.  With `slot_word`, which states that `c` lies within the transform's error bound
over `N` of the exact `X_k/N`, `fftCoeffs_tight` gives `TightBridge`.
-/

namespace Library.Numerics.Fourier.Bridge

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded point_bounded add_bounded mul_bounded mulB_le rho rho_le
  one_le_rho nextUp_dist nextDown_dist)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.Interval.Cells (size_word idx)
open Library.Numerics.Fourier.Fft (levels fftWith fft abs_value abs_finite_iff)
open LeanExe.Dialect LeanExe.ProofKit LeanExe.ProofKit.F64Adjacent

set_option exponentiation.threshold 4096

/-! ### Tight steps -/

theorem bnn {I : Interval} {B : ℝ} (h : Bounded I B) : 0 ≤ B :=
  (abs_nonneg _).trans h.2.2.2.1

theorem mulT {X Y : Interval} {A B : ℝ} (hX : Bounded X A) (hY : Bounded Y B)
    (h : A * B ≤ 2 ^ 890) : Bounded (mul X Y) (rho * (A * B) + 1 / 2 ^ 1073) := by
  have hA := bnn hX
  have hB := bnn hY
  have key : (1 + u) * (A * B) + η < 2 ^ 900 := by
    rw [u_eq, η_eq]
    have : (1 + 1 / 2 ^ 53 : ℝ) * (A * B) ≤ (1 + 1 / 2 ^ 53) * 2 ^ 890 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ 890 + 1 / 2 ^ 1075 < 2 ^ 900 := by norm_num
    linarith
  exact (mul_bounded hX hY key).mono (mulB_le (mul_nonneg hA hB))

theorem divT {X : Interval} {A : ℝ} (hX : Bounded X A) {d : Float} (fd : Finite d.toBits)
    (hd : 1 ≤ value d.toBits) (h : A ≤ 2 ^ 890) :
    Bounded (div X (point d)) (rho * (A / value d.toBits) + 1 / 2 ^ 1073) := by
  have hA := bnn hX
  have hq : A / value d.toBits ≤ A := div_le_self hA hd
  have hq0 : 0 ≤ A / value d.toBits := div_nonneg hA (by linarith)
  have key : (1 + u) * (A / value d.toBits) + η < 2 ^ 900 := by
    rw [u_eq, η_eq]
    have : (1 + 1 / 2 ^ 53 : ℝ) * (A / value d.toBits) ≤ (1 + 1 / 2 ^ 53) * 2 ^ 890 :=
      mul_le_mul_of_nonneg_left (hq.trans h) (by positivity)
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ 890 + 1 / 2 ^ 1075 < 2 ^ 900 := by norm_num
    linarith
  refine (div_point_bounded hX fd hd key).mono ?_
  have := mulB_le (W := A / value d.toBits) (B := 1) (by rw [mul_one]; exact hq0)
  simpa only [mul_one] using this

theorem addT {P Q : Interval} {A B : ℝ} (hP : Bounded P A) (hQ : Bounded Q B)
    (h : A + B ≤ 2 ^ 890) : Bounded (add P Q) (rho * (A + B) + 1 / 2 ^ 1074) := by
  have hA := bnn hP
  have hB := bnn hQ
  have key : (1 + u) * (A + B) < 2 ^ 900 := by
    rw [u_eq]
    have : (1 + 1 / 2 ^ 53 : ℝ) * (A + B) ≤ (1 + 1 / 2 ^ 53) * 2 ^ 890 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ 890 < 2 ^ 900 := by norm_num
    linarith
  have := add_bounded hP hQ key
  have e : (1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 =
      rho * (A + B) + 1 / 2 ^ 1074 := by
    unfold rho; ring
  rwa [e] at this

/-- `ρ x ≤ (1 + 2^-51) x'` for `0 ≤ x ≤ x'`. -/
theorem rho_step {x x' : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') : rho * x ≤ (1 + 1 / 2 ^ 51) * x' :=
  mul_le_mul rho_le h h0 (by positivity)

/-- `c x ≤ x / 2^e` for a numeral `c ≤ 2^-e` and `0 ≤ x`. -/
theorem small_mul {c x : ℝ} (e : ℕ) (hc : c ≤ 1 / 2 ^ e) (hx : 0 ≤ x) : c * x ≤ x / 2 ^ e := by
  have := mul_le_mul_of_nonneg_right hc hx
  rw [one_div_mul_eq_div] at this
  exact this

/-! ### The radius -/

/-- The final step of `radiusI_tight`, with the real bounds of its two summands. -/
theorem radius_final {P ev F T S B6 D4 : ℝ} (hP0 : 0 ≤ P) (he0 : 0 ≤ ev) (hF0 : 0 ≤ F)
    (hT0 : 0 ≤ T) (hS0 : 0 ≤ S) (h0 : 0 ≤ B6 + D4)
    (hB6 : B6 ≤ (1 + 1 / 2 ^ 51) ^ 6 * P + (1 + 1 / 2 ^ 51) * ev + 1 / 2 ^ 967)
    (hD4 : D4 ≤ (1 + 1 / 2 ^ 51) ^ 4 * (1 + 1 / 2 ^ 20) * F + (1 + 1 / 2 ^ 51) ^ 2 * T +
      S / 2 ^ 1068 + 1 / 2 ^ 1028) :
    rho * (B6 + D4) + 1 / 2 ^ 1074 ≤
      (P + ev + (F + T)) * (1 + 1 / 2 ^ 17) + S / 2 ^ 1060 + 1 / 2 ^ 950 := by
  have hR := rho_step h0 (add_le_add hB6 hD4)
  have e : (1 + 1 / 2 ^ 51 : ℝ) * ((1 + 1 / 2 ^ 51) ^ 6 * P + (1 + 1 / 2 ^ 51) * ev +
      1 / 2 ^ 967 + ((1 + 1 / 2 ^ 51) ^ 4 * (1 + 1 / 2 ^ 20) * F + (1 + 1 / 2 ^ 51) ^ 2 * T +
      S / 2 ^ 1068 + 1 / 2 ^ 1028)) =
      (1 + 1 / 2 ^ 51) ^ 7 * P + (1 + 1 / 2 ^ 51) ^ 2 * ev +
        (1 + 1 / 2 ^ 51) ^ 5 * (1 + 1 / 2 ^ 20) * F + (1 + 1 / 2 ^ 51) ^ 3 * T +
        (1 + 1 / 2 ^ 51) / 2 ^ 1068 * S + (1 + 1 / 2 ^ 51) * (1 / 2 ^ 967 + 1 / 2 ^ 1028) := by
    ring
  have q7 := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 51 : ℝ) ^ 7 ≤ 1 + 1 / 2 ^ 17 by
    norm_num) hP0
  have q2 := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 51 : ℝ) ^ 2 ≤ 1 + 1 / 2 ^ 17 by
    norm_num) he0
  have q5 := mul_le_mul_of_nonneg_right
    (show (1 + 1 / 2 ^ 51 : ℝ) ^ 5 * (1 + 1 / 2 ^ 20) ≤ 1 + 1 / 2 ^ 17 by norm_num) hF0
  have q3 := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 51 : ℝ) ^ 3 ≤ 1 + 1 / 2 ^ 17 by
    norm_num) hT0
  have qS := small_mul 1060 (show (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1068 ≤ 1 / 2 ^ 1060 by norm_num) hS0
  have qc : (1 + 1 / 2 ^ 51 : ℝ) * (1 / 2 ^ 967 + 1 / 2 ^ 1028) + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 950 := by
    norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- Under the magnitudes of `ModerateBridge`, the radius is accepted with ends at most
`r (1 + 2^-17) + M/2^1060 + 2^-950` in magnitude, for the real radius `r` and the mass `M`. -/
theorem radiusI_tight (xs : Array Float) (L M2 eta : Float) (m : ℕ) (n mw : UInt64)
    (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28) (hn : n.toNat = 2 ^ m) (hmw : mw.toNat = m)
    (hf : ∀ v ∈ xs, Finite v.toBits) (fL : Finite L.toBits) (pL : 0 < value L.toBits)
    (hL : value L.toBits ≤ 2 ^ 100) (fM : Finite M2.toBits) (pM : 0 ≤ value M2.toBits)
    (hM2 : value M2.toBits ≤ 2 ^ 100) (fe : Finite eta.toBits) (pe : 0 ≤ value eta.toBits)
    (he : value eta.toBits ≤ 2 ^ 100) (hS : mass xs ≤ 2 ^ 500) :
    Bounded (radiusI xs L M2 eta n mw)
      ((value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m) ^ 2) + value eta.toBits +
        (m * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000) / 2 ^ m) * (1 + 1 / 2 ^ 17) +
        mass xs / 2 ^ 1060 + 1 / 2 ^ 950) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨fn, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n (by omega)
  obtain ⟨fmw, vmw⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact mw (by omega)
  have vn' : value n.toFloat.toBits = 2 ^ m := by
    have := abs_nonpos_iff.mp vn; rw [hn] at this; push_cast at this; linarith
  have vm' : value mw.toFloat.toBits = m := by
    have := abs_nonpos_iff.mp vmw; rw [hmw] at this; linarith
  have hN1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hN28 : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have hn1 : 1 ≤ value n.toFloat.toBits := by rw [vn']; exact hN1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm28 : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hS0 : 0 ≤ mass xs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the points
  have bL : Bounded (point L) (value L.toBits) := by
    have := point_bounded fL; rwa [abs_of_pos pL] at this
  have bM : Bounded (point M2) (value M2.toBits) := by
    have := point_bounded fM; rwa [abs_of_nonneg pM] at this
  have be : Bounded (point eta) (value eta.toBits) := by
    have := point_bounded fe; rwa [abs_of_nonneg pe] at this
  have bm : Bounded (point mw.toFloat) m := by
    have := point_bounded fmw; rwa [vm', abs_of_nonneg hm0] at this
  have br : Bounded (point fftRate) (5 / 2 ^ 49) := by
    have := point_bounded fftRate_value.1; rwa [fftRate_value.2, abs_of_pos (by norm_num)] at this
  have bt : Bounded (point fftTiny) (1 / 2 ^ 1000) := by
    have := point_bounded fftTiny_value.1; rwa [fftTiny_value.2, abs_of_pos (by norm_num)] at this
  have hsz' : (xs.size : ℝ) = 2 * 2 ^ m := by rw [hsz]; push_cast; rfl
  have bmass := massI_fine xs (by omega) hf (by
    show mass xs ≤ 2 ^ 800
    linarith [show (2 : ℝ) ^ 500 ≤ 2 ^ 800 by norm_num])
  have hMh' : (1 + (xs.size : ℝ) / 2 ^ 50) * (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| +
      xs.size / 2 ^ 1072) ≤ (1 + 1 / 2 ^ 20) * mass xs + 1 / 2 ^ 1040 := by
    have e : (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|) = mass xs := rfl
    rw [e, hsz']
    have h1 : 2 * (2 : ℝ) ^ m / 2 ^ 50 ≤ 1 / 2 ^ 20 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : 2 * (2 : ℝ) ^ m / 2 ^ 1072 ≤ 1 / 2 ^ 1043 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : 0 ≤ 2 * (2 : ℝ) ^ m / 2 ^ 1072 := by positivity
    calc (1 + 2 * (2 : ℝ) ^ m / 2 ^ 50) * (mass xs + 2 * 2 ^ m / 2 ^ 1072)
        ≤ (1 + 1 / 2 ^ 20) * (mass xs + 1 / 2 ^ 1043) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (1 + 1 / 2 ^ 20) * mass xs + (1 + 1 / 2 ^ 20) / 2 ^ 1043 := by ring
      _ ≤ (1 + 1 / 2 ^ 20) * mass xs + 1 / 2 ^ 1040 := by
          have : (1 + 1 / 2 ^ 20 : ℝ) / 2 ^ 1043 ≤ 1 / 2 ^ 1040 := by norm_num
          linarith
  set Mh := (1 + (xs.size : ℝ) / 2 ^ 50) * (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| +
    xs.size / 2 ^ 1072)
  clear_value Mh
  have hMh0 : 0 ≤ Mh := bnn bmass
  have hMhb : Mh ≤ 2 ^ 502 := by
    have : (1 + 1 / 2 ^ 20 : ℝ) * mass xs ≤ (1 + 1 / 2 ^ 20) * 2 ^ 500 :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have : (1 + 1 / 2 ^ 20 : ℝ) * 2 ^ 500 + 1 / 2 ^ 1040 ≤ 2 ^ 502 := by norm_num
    linarith
  set Lv := value L.toBits
  set Mv := value M2.toBits
  set ev := value eta.toBits
  set S := mass xs
  set N : ℝ := 2 ^ m
  have hLL : Lv * Lv ≤ 2 ^ 200 := by
    have := mul_le_mul hL hL pL.le (by positivity)
    rw [← pow_add] at this; exact this
  have hLL0 : 0 ≤ Lv * Lv := mul_nonneg pL.le pL.le
  have hLM : Lv * Lv * Mv ≤ 2 ^ 300 := by
    have := mul_le_mul hLL hM2 pM (by positivity)
    rw [← pow_add] at this; exact this
  have hLM0 : 0 ≤ Lv * Lv * Mv := mul_nonneg hLL0 pM
  -- the alias part
  have c1 := mulT bL bL (by linarith [show (2 : ℝ) ^ 200 ≤ 2 ^ 890 by norm_num])
  have hB1 : rho * (Lv * Lv) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) * (Lv * Lv) + 1 / 2 ^ 1073 := by
    linarith [rho_step hLL0 le_rfl]
  have hB1c : rho * (Lv * Lv) + 1 / 2 ^ 1073 ≤ 2 ^ 202 := by
    have := rho_step hLL0 hLL
    have : (1 + 1 / 2 ^ 51 : ℝ) * 2 ^ 200 + 1 / 2 ^ 1073 ≤ 2 ^ 202 := by norm_num
    linarith
  have c2 := mulT c1 bM (by
    have := mul_le_mul hB1c hM2 pM (by positivity)
    linarith [show (2 : ℝ) ^ 202 * 2 ^ 100 ≤ 2 ^ 890 by norm_num])
  set B1 := rho * (Lv * Lv) + 1 / 2 ^ 1073
  clear_value B1
  have hB10 : 0 ≤ B1 := bnn c1
  have hB2 : rho * (B1 * Mv) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) ^ 2 * (Lv * Lv * Mv) +
      1 / 2 ^ 971 := by
    have := rho_step (mul_nonneg hB10 pM) (mul_le_mul_of_nonneg_right hB1 pM)
    have e : (1 + 1 / 2 ^ 51 : ℝ) * (((1 + 1 / 2 ^ 51) * (Lv * Lv) + 1 / 2 ^ 1073) * Mv) =
        (1 + 1 / 2 ^ 51) ^ 2 * (Lv * Lv * Mv) + (1 + 1 / 2 ^ 51) / 2 ^ 1073 * Mv := by ring
    have h1 : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1073 * Mv ≤ (1 + 1 / 2 ^ 51) / 2 ^ 1073 * 2 ^ 100 :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1073 * 2 ^ 100 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 971 := by norm_num
    linarith
  have hB2c : rho * (B1 * Mv) + 1 / 2 ^ 1073 ≤ 2 ^ 303 := by
    have := mul_le_mul_of_nonneg_left hLM (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ 2 by positivity)
    have : (1 + 1 / 2 ^ 51 : ℝ) ^ 2 * 2 ^ 300 + 1 / 2 ^ 971 ≤ 2 ^ 303 := by norm_num
    linarith
  have c3 := divT c2 three_value.1 (by rw [three_value.2]; norm_num)
    (by linarith [show (2 : ℝ) ^ 303 ≤ 2 ^ 890 by norm_num])
  rw [three_value.2] at c3
  set B2 := rho * (B1 * Mv) + 1 / 2 ^ 1073
  clear_value B2
  have hB20 : 0 ≤ B2 := bnn c2
  have hB3 : rho * (B2 / 3) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) ^ 3 * (Lv * Lv * Mv) / 3 +
      1 / 2 ^ 970 := by
    have := rho_step (by positivity) (div_le_div_of_nonneg_right hB2 (by norm_num : (0:ℝ) ≤ 3))
    have e : (1 + 1 / 2 ^ 51 : ℝ) * (((1 + 1 / 2 ^ 51) ^ 2 * (Lv * Lv * Mv) + 1 / 2 ^ 971) / 3) =
        (1 + 1 / 2 ^ 51) ^ 3 * (Lv * Lv * Mv) / 3 + (1 + 1 / 2 ^ 51) / 2 ^ 971 / 3 := by ring
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 971 / 3 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 970 := by norm_num
    linarith
  have hB3c : rho * (B2 / 3) + 1 / 2 ^ 1073 ≤ 2 ^ 304 := by
    have := mul_le_mul_of_nonneg_left hLM (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ 3 by positivity)
    have : (1 + 1 / 2 ^ 51 : ℝ) ^ 3 * 2 ^ 300 / 3 + 1 / 2 ^ 970 ≤ 2 ^ 304 := by norm_num
    linarith
  have c4 := divT c3 fn hn1 (by linarith [show (2 : ℝ) ^ 304 ≤ 2 ^ 890 by norm_num])
  rw [vn'] at c4
  set B3 := rho * (B2 / 3) + 1 / 2 ^ 1073
  clear_value B3
  have hB30 : 0 ≤ B3 := bnn c3
  have hB4 : rho * (B3 / N) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) ^ 4 * (Lv * Lv * Mv) / 3 / N +
      1 / 2 ^ 969 := by
    have := rho_step (by positivity) (div_le_div_of_nonneg_right hB3 (by positivity : (0:ℝ) ≤ N))
    have e : (1 + 1 / 2 ^ 51 : ℝ) *
        (((1 + 1 / 2 ^ 51) ^ 3 * (Lv * Lv * Mv) / 3 + 1 / 2 ^ 970) / N) =
        (1 + 1 / 2 ^ 51) ^ 4 * (Lv * Lv * Mv) / 3 / N + (1 + 1 / 2 ^ 51) / 2 ^ 970 / N := by ring
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 970 / N ≤ (1 + 1 / 2 ^ 51) / 2 ^ 970 :=
      div_le_self (by positivity) hN1
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 970 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 969 := by norm_num
    linarith
  have hB4c : rho * (B3 / N) + 1 / 2 ^ 1073 ≤ 2 ^ 305 := by
    have := rho_step (by positivity) ((div_le_self hB30 hN1).trans hB3c)
    have : (1 + 1 / 2 ^ 51 : ℝ) * 2 ^ 304 + 1 / 2 ^ 1073 ≤ 2 ^ 305 := by norm_num
    linarith
  have c5 := divT c4 fn hn1 (by linarith [show (2 : ℝ) ^ 305 ≤ 2 ^ 890 by norm_num])
  rw [vn'] at c5
  set B4 := rho * (B3 / N) + 1 / 2 ^ 1073
  clear_value B4
  have hB40 : 0 ≤ B4 := bnn c4
  have hB5 : rho * (B4 / N) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) ^ 5 * (Lv * Lv * Mv) / 3 / N / N +
      1 / 2 ^ 968 := by
    have := rho_step (by positivity) (div_le_div_of_nonneg_right hB4 (by positivity : (0:ℝ) ≤ N))
    have e : (1 + 1 / 2 ^ 51 : ℝ) *
        (((1 + 1 / 2 ^ 51) ^ 4 * (Lv * Lv * Mv) / 3 / N + 1 / 2 ^ 969) / N) =
        (1 + 1 / 2 ^ 51) ^ 5 * (Lv * Lv * Mv) / 3 / N / N + (1 + 1 / 2 ^ 51) / 2 ^ 969 / N := by
      ring
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 969 / N ≤ (1 + 1 / 2 ^ 51) / 2 ^ 969 :=
      div_le_self (by positivity) hN1
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 969 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 968 := by norm_num
    linarith
  have hB5c : rho * (B4 / N) + 1 / 2 ^ 1073 ≤ 2 ^ 306 := by
    have := rho_step (by positivity) ((div_le_self hB40 hN1).trans hB4c)
    have : (1 + 1 / 2 ^ 51 : ℝ) * 2 ^ 305 + 1 / 2 ^ 1073 ≤ 2 ^ 306 := by norm_num
    linarith
  have c6 := addT c5 be (by linarith [show (2 : ℝ) ^ 306 + 2 ^ 100 ≤ 2 ^ 890 by norm_num])
  set B5 := rho * (B4 / N) + 1 / 2 ^ 1073
  clear_value B5
  have hB50 : 0 ≤ B5 := bnn c5
  have hB6 : rho * (B5 + ev) + 1 / 2 ^ 1074 ≤ (1 + 1 / 2 ^ 51) ^ 6 * (Lv * Lv * Mv) / 3 / N / N +
      (1 + 1 / 2 ^ 51) * ev + 1 / 2 ^ 967 := by
    have := rho_step (by positivity) (add_le_add_right hB5 ev)
    have e : (1 + 1 / 2 ^ 51 : ℝ) *
        ((1 + 1 / 2 ^ 51) ^ 5 * (Lv * Lv * Mv) / 3 / N / N + 1 / 2 ^ 968 + ev) =
        (1 + 1 / 2 ^ 51) ^ 6 * (Lv * Lv * Mv) / 3 / N / N + (1 + 1 / 2 ^ 51) * ev +
          (1 + 1 / 2 ^ 51) / 2 ^ 968 := by ring
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 968 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 967 := by norm_num
    linarith
  have hB6c : rho * (B5 + ev) + 1 / 2 ^ 1074 ≤ 2 ^ 308 := by
    have := rho_step (by positivity) (add_le_add hB5c he)
    have : (1 + 1 / 2 ^ 51 : ℝ) * (2 ^ 306 + 2 ^ 100) + 1 / 2 ^ 1074 ≤ 2 ^ 308 := by norm_num
    linarith
  -- the transform's part
  have hmr : (m : ℝ) * (5 / 2 ^ 49) ≤ 1 / 2 ^ 40 := by
    have : (m : ℝ) * (5 / 2 ^ 49) ≤ 28 * (5 / 2 ^ 49) :=
      mul_le_mul_of_nonneg_right hm28 (by positivity)
    have : (28 : ℝ) * (5 / 2 ^ 49) ≤ 1 / 2 ^ 40 := by norm_num
    linarith
  have hmr0 : 0 ≤ (m : ℝ) * (5 / 2 ^ 49) := by positivity
  have d1 := mulT bm br (by linarith [show (1 : ℝ) / 2 ^ 40 ≤ 2 ^ 890 by norm_num])
  have hD1 : rho * (m * (5 / 2 ^ 49)) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) * (m * (5 / 2 ^ 49)) +
      1 / 2 ^ 1073 := by linarith [rho_step hmr0 le_rfl]
  have hD1c : rho * (m * (5 / 2 ^ 49)) + 1 / 2 ^ 1073 ≤ 1 := by
    have := rho_step hmr0 hmr
    have : (1 + 1 / 2 ^ 51 : ℝ) * (1 / 2 ^ 40) + 1 / 2 ^ 1073 ≤ 1 := by norm_num
    linarith
  have d2 := mulT d1 bmass (by
    have := mul_le_mul hD1c hMhb hMh0 (by norm_num)
    linarith [show (2 : ℝ) ^ 502 ≤ 2 ^ 890 by norm_num])
  set D1 := rho * (m * (5 / 2 ^ 49)) + 1 / 2 ^ 1073
  clear_value D1
  have hD10 : 0 ≤ D1 := bnn d1
  have hD2 : rho * (D1 * Mh) + 1 / 2 ^ 1073 ≤
      (1 + 1 / 2 ^ 51) ^ 2 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
      S / 2 ^ 1070 + 1 / 2 ^ 1030 := by
    have := rho_step (mul_nonneg hD10 hMh0) (mul_le_mul hD1 hMh' hMh0 (by positivity))
    have e : (1 + 1 / 2 ^ 51 : ℝ) * (((1 + 1 / 2 ^ 51) * (m * (5 / 2 ^ 49)) + 1 / 2 ^ 1073) *
        ((1 + 1 / 2 ^ 20) * S + 1 / 2 ^ 1040)) =
        (1 + 1 / 2 ^ 51) ^ 2 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
          (1 + 1 / 2 ^ 51) ^ 2 / 2 ^ 1040 * (m * (5 / 2 ^ 49)) +
          (1 + 1 / 2 ^ 51) * (1 + 1 / 2 ^ 20) / 2 ^ 1073 * S +
          (1 + 1 / 2 ^ 51) / 2 ^ 1073 / 2 ^ 1040 := by ring
    have h1 : (1 + 1 / 2 ^ 51 : ℝ) ^ 2 / 2 ^ 1040 * (m * (5 / 2 ^ 49)) ≤
        (1 + 1 / 2 ^ 51) ^ 2 / 2 ^ 1040 * (1 / 2 ^ 40) :=
      mul_le_mul_of_nonneg_left hmr (by positivity)
    have h2 := small_mul 1070
      (show (1 + 1 / 2 ^ 51 : ℝ) * (1 + 1 / 2 ^ 20) / 2 ^ 1073 ≤ 1 / 2 ^ 1070 by norm_num) hS0
    have : (1 + 1 / 2 ^ 51 : ℝ) ^ 2 / 2 ^ 1040 * (1 / 2 ^ 40) +
        (1 + 1 / 2 ^ 51) / 2 ^ 1073 / 2 ^ 1040 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 1030 := by norm_num
    linarith
  have hD2c : rho * (D1 * Mh) + 1 / 2 ^ 1073 ≤ 2 ^ 509 := by
    have := rho_step (mul_nonneg hD10 hMh0) (mul_le_mul hD1c hMhb hMh0 (by norm_num))
    have : (1 + 1 / 2 ^ 51 : ℝ) * (1 * 2 ^ 502) + 1 / 2 ^ 1073 ≤ 2 ^ 509 := by norm_num
    linarith
  have d3 := addT d2 bt (by linarith [show (2 : ℝ) ^ 509 + 1 / 2 ^ 1000 ≤ 2 ^ 890 by norm_num])
  set D2 := rho * (D1 * Mh) + 1 / 2 ^ 1073
  clear_value D2
  have hD20 : 0 ≤ D2 := bnn d2
  have hD3 : rho * (D2 + 1 / 2 ^ 1000) + 1 / 2 ^ 1074 ≤
      (1 + 1 / 2 ^ 51) ^ 3 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
      (1 + 1 / 2 ^ 51) / 2 ^ 1000 + S / 2 ^ 1069 + 1 / 2 ^ 1029 := by
    have := rho_step (by positivity) (add_le_add_right hD2 (1 / 2 ^ 1000))
    have e : (1 + 1 / 2 ^ 51 : ℝ) *
        ((1 + 1 / 2 ^ 51) ^ 2 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
          S / 2 ^ 1070 + 1 / 2 ^ 1030 + 1 / 2 ^ 1000) =
        (1 + 1 / 2 ^ 51) ^ 3 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
          (1 + 1 / 2 ^ 51) / 2 ^ 1000 + (1 + 1 / 2 ^ 51) / 2 ^ 1070 * S +
          (1 + 1 / 2 ^ 51) / 2 ^ 1030 := by ring
    have h2 := small_mul 1069
      (show (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1069 by norm_num) hS0
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1030 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 1029 := by norm_num
    linarith
  have hD3c : rho * (D2 + 1 / 2 ^ 1000) + 1 / 2 ^ 1074 ≤ 2 ^ 510 := by
    have := rho_step (by positivity) (add_le_add_right hD2c (1 / 2 ^ 1000))
    have : (1 + 1 / 2 ^ 51 : ℝ) * (2 ^ 509 + 1 / 2 ^ 1000) + 1 / 2 ^ 1074 ≤ 2 ^ 510 := by norm_num
    linarith
  have d4 := divT d3 fn hn1 (by linarith [show (2 : ℝ) ^ 510 ≤ 2 ^ 890 by norm_num])
  rw [vn'] at d4
  set D3 := rho * (D2 + 1 / 2 ^ 1000) + 1 / 2 ^ 1074
  clear_value D3
  have hD30 : 0 ≤ D3 := bnn d3
  set F := m * (5 / 2 ^ 49) * S / N with hF
  set T := 1 / 2 ^ 1000 / N with hT
  clear_value F T
  have hD4 : rho * (D3 / N) + 1 / 2 ^ 1073 ≤ (1 + 1 / 2 ^ 51) ^ 4 * (1 + 1 / 2 ^ 20) * F +
      (1 + 1 / 2 ^ 51) ^ 2 * T + S / 2 ^ 1068 + 1 / 2 ^ 1028 := by
    have := rho_step (by positivity) (div_le_div_of_nonneg_right hD3 (by positivity : (0:ℝ) ≤ N))
    have e : (1 + 1 / 2 ^ 51 : ℝ) *
        (((1 + 1 / 2 ^ 51) ^ 3 * (1 + 1 / 2 ^ 20) * (m * (5 / 2 ^ 49) * S) +
          (1 + 1 / 2 ^ 51) / 2 ^ 1000 + S / 2 ^ 1069 + 1 / 2 ^ 1029) / N) =
        (1 + 1 / 2 ^ 51) ^ 4 * (1 + 1 / 2 ^ 20) * F + (1 + 1 / 2 ^ 51) ^ 2 * T +
          ((1 + 1 / 2 ^ 51) / 2 ^ 1069 * S + (1 + 1 / 2 ^ 51) / 2 ^ 1029) / N := by
      rw [hF, hT]; ring
    have hpos : 0 ≤ (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1069 * S + (1 + 1 / 2 ^ 51) / 2 ^ 1029 := by
      positivity
    have h1 : ((1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1069 * S + (1 + 1 / 2 ^ 51) / 2 ^ 1029) / N ≤
        (1 + 1 / 2 ^ 51) / 2 ^ 1069 * S + (1 + 1 / 2 ^ 51) / 2 ^ 1029 := div_le_self hpos hN1
    have h2 := small_mul 1068
      (show (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1069 ≤ 1 / 2 ^ 1068 by norm_num) hS0
    have : (1 + 1 / 2 ^ 51 : ℝ) / 2 ^ 1029 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 1028 := by norm_num
    linarith
  have hD4c : rho * (D3 / N) + 1 / 2 ^ 1073 ≤ 2 ^ 511 := by
    have := rho_step (by positivity) ((div_le_self hD30 hN1).trans hD3c)
    have : (1 + 1 / 2 ^ 51 : ℝ) * 2 ^ 510 + 1 / 2 ^ 1073 ≤ 2 ^ 511 := by norm_num
    linarith
  have cR := addT c6 d4 (by linarith [show (2 : ℝ) ^ 308 + 2 ^ 511 ≤ 2 ^ 890 by norm_num])
  unfold radiusI
  refine cR.mono ?_
  set B6 := rho * (B5 + ev) + 1 / 2 ^ 1074
  set D4 := rho * (D3 / N) + 1 / 2 ^ 1073
  clear_value B6 D4
  have hP : (1 + 1 / 2 ^ 51 : ℝ) ^ 6 * (Lv * Lv * Mv) / 3 / N / N =
      (1 + 1 / 2 ^ 51) ^ 6 * (Lv ^ 2 * Mv / (3 * N ^ 2)) := by
    field_simp
  rw [hP] at hB6
  have eT : (m * (5 / 2 ^ 49) * S + 1 / 2 ^ 1000) / N = F + T := by rw [hF, hT]; ring
  rw [eT]
  exact radius_final (by positivity) pe (by rw [hF]; positivity) (by rw [hT]; positivity) hS0
    (add_nonneg (bnn c6) (bnn d4)) hB6 hD4

/-! ### An entry -/

/-- An accepted entry `add (div (point w) (point n)) (around R.hi)` has its ends within
`(|c| + R)/2^49 + 2^-1070` of `c - R` and `c + R`, for `c = w/n` with `n ≥ 1` and `R = R.hi ≥ 0`,
when `|c|` and `R` are at most `2^600`. -/
theorem entry_tight {R : Interval} (fRh : Finite R.hi.toBits) (hr0 : 0 ≤ value R.hi.toBits)
    (hRb : value R.hi.toBits ≤ 2 ^ 600) {w n : Float} (fw : Finite w.toBits)
    (fn : Finite n.toBits) (hn : 1 ≤ value n.toBits)
    (hc : |value w.toBits / value n.toBits| ≤ 2 ^ 600)
    (hE : (add (div (point w) (point n)) (around R.hi)).status = 0) :
    |value (add (div (point w) (point n)) (around R.hi)).lo.toBits -
        (value w.toBits / value n.toBits - value R.hi.toBits)| ≤
      (|value w.toBits / value n.toBits| + value R.hi.toBits) / 2 ^ 49 + 1 / 2 ^ 1070 ∧
    |value (add (div (point w) (point n)) (around R.hi)).hi.toBits -
        (value w.toBits / value n.toBits + value R.hi.toBits)| ≤
      (|value w.toBits / value n.toBits| + value R.hi.toBits) / 2 ^ 49 + 1 / 2 ^ 1070 := by
  have hn0 : value n.toBits ≠ 0 := by intro h0; rw [h0] at hn; norm_num at hn
  have hmag : Wasm.IEEE64.scaledMagnitude n.toBits ≠ 0 := by
    intro h0
    apply hn0
    simp only [value, Wasm.IEEE64.scaledValue, h0]
    split <;> simp
  obtain ⟨fφ, eφ⟩ := F64DivBounds.div_real_mixed _ _ fw fn hmag
    (hc.trans_lt (by norm_num))
  have eφ' : |value (Wasm.IEEE64.div w.toBits n.toBits) - value w.toBits / value n.toBits| ≤
      1 / 2 ^ 53 * |value w.toBits / value n.toBits| + 1 / 2 ^ 1075 := by
    have h := eφ
    have hu : CodeLib.IEEE64.unitRoundoff64 = (1 / 2 ^ 53 : ℝ) := u_eq
    have he : CodeLib.IEEE64.multiplicationUnderflowEpsilon = (1 / 2 ^ 1075 : ℝ) := η_eq
    rwa [hu, he] at h
  set c := value w.toBits / value n.toBits with hcdef
  set φ := Wasm.IEEE64.div w.toBits n.toBits
  set Rv := value R.hi.toBits
  -- the quotient's ends
  obtain ⟨sD, -, -⟩ := add_sound hE
  have eD := div_eq_divCore sD
  have sC : (divCore (point w) (point n)).status = 0 := by rw [← eD]; exact sD
  obtain ⟨fDl, fDh, vDl, vDh⟩ := divCore_values sC
  have hpw : point w = ⟨0, w, w⟩ := point_eq_of fw
  have hpn : point n = ⟨0, n, n⟩ := point_eq_of fn
  have vDl' : value (div (point w) (point n)).lo.toBits = value (nextDown φ) := by
    rw [eD, vDl]; simp only [hpw, hpn, min_self]; rfl
  have vDh' : value (div (point w) (point n)).hi.toBits = value (nextUp φ) := by
    rw [eD, vDh]; simp only [hpw, hpn, max_self]; rfl
  have fDl' : Finite (div (point w) (point n)).lo.toBits := by rw [eD]; exact fDl
  have fDh' : Finite (div (point w) (point n)).hi.toBits := by rw [eD]; exact fDh
  set D := div (point w) (point n)
  have dl := nextDown_dist fφ
  have dh := nextUp_dist fφ
  rw [← vDl'] at dl
  rw [← vDh'] at dh
  have aφ := abs_sub_abs_le_abs_sub (value φ) c
  -- the widening
  obtain ⟨fneg, vneg⟩ := neg_value fRh
  have hA : around R.hi = ⟨0, -R.hi, R.hi⟩ := by
    unfold around
    exact make_eq_of fneg fRh (by rw [vneg]; linarith)
  -- the sum's ends
  obtain ⟨hst, hv⟩ := join_endpoints (ok := D.status == 0 && (around R.hi).status == 0)
    (outAdd_outward false D.lo (around R.hi).lo).lower.1
    (outAdd_outward true D.hi (around R.hi).hi).upper.1
  have hE' : (join (D.status == 0 && (around R.hi).status == 0) (outAdd false D.lo (around R.hi).lo)
      (outAdd true D.hi (around R.hi).hi)).status = 0 := hE
  obtain ⟨el, eh⟩ := hv hE'
  obtain ⟨-, ⟨⟨-, -⟩, fψl, -⟩, ⟨-, -⟩, fψh, -⟩ := hst.mp hE'
  have elo : (around R.hi).lo = -R.hi := by rw [hA]
  have ehi : (around R.hi).hi = R.hi := by rw [hA]
  rw [elo] at fψl
  rw [ehi] at fψh
  have el' : (add D (around R.hi)).lo.toBits =
      nextDown (Wasm.IEEE64.add D.lo.toBits (-R.hi).toBits) := by
    have h2 : nextDown (Wasm.IEEE64.add D.lo.toBits (around R.hi).lo.toBits) =
        nextDown (Wasm.IEEE64.add D.lo.toBits (-R.hi).toBits) := by rw [elo]
    exact el.trans h2
  have eh' : (add D (around R.hi)).hi.toBits =
      nextUp (Wasm.IEEE64.add D.hi.toBits R.hi.toBits) := by
    have h2 : nextUp (Wasm.IEEE64.add D.hi.toBits (around R.hi).hi.toBits) =
        nextUp (Wasm.IEEE64.add D.hi.toBits R.hi.toBits) := by rw [ehi]
    exact eh.trans h2
  have hDl : |value D.lo.toBits| ≤ 2 ^ 602 := by
    have := abs_sub_abs_le_abs_sub (value D.lo.toBits) (value φ)
    have : |value φ| ≤ 2 ^ 601 := by
      have : (1 : ℝ) / 2 ^ 53 * |c| ≤ 1 / 2 ^ 53 * 2 ^ 600 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      have : (1 : ℝ) / 2 ^ 53 * 2 ^ 600 + 1 / 2 ^ 1075 + 2 ^ 600 ≤ 2 ^ 601 := by norm_num
      linarith
    have : |value φ| / 2 ^ 52 ≤ 2 ^ 601 / 2 ^ 52 := div_le_div_of_nonneg_right this (by positivity)
    have : (2 : ℝ) ^ 601 + 2 ^ 601 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 2 ^ 602 := by norm_num
    linarith
  have hDh : |value D.hi.toBits| ≤ 2 ^ 602 := by
    have := abs_sub_abs_le_abs_sub (value D.hi.toBits) (value φ)
    have : |value φ| ≤ 2 ^ 601 := by
      have : (1 : ℝ) / 2 ^ 53 * |c| ≤ 1 / 2 ^ 53 * 2 ^ 600 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      have : (1 : ℝ) / 2 ^ 53 * 2 ^ 600 + 1 / 2 ^ 1075 + 2 ^ 600 ≤ 2 ^ 601 := by norm_num
      linarith
    have : |value φ| / 2 ^ 52 ≤ 2 ^ 601 / 2 ^ 52 := div_le_div_of_nonneg_right this (by positivity)
    have : (2 : ℝ) ^ 601 + 2 ^ 601 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 2 ^ 602 := by norm_num
    linarith
  have hsl : |value D.lo.toBits + value (-R.hi).toBits| < 2 ^ 1024 - 2 ^ 970 := by
    rw [vneg]
    have := abs_sub (value D.lo.toBits) Rv
    have : |Rv| = Rv := abs_of_nonneg hr0
    have : (2 : ℝ) ^ 602 + 2 ^ 600 < 2 ^ 1024 - 2 ^ 970 := by norm_num
    rw [← sub_eq_add_neg]; linarith
  have hsh : |value D.hi.toBits + value R.hi.toBits| < 2 ^ 1024 - 2 ^ 970 := by
    have := abs_add_le (value D.hi.toBits) Rv
    have : |Rv| = Rv := abs_of_nonneg hr0
    have : (2 : ℝ) ^ 602 + 2 ^ 600 < 2 ^ 1024 - 2 ^ 970 := by norm_num
    linarith
  obtain ⟨-, eψl⟩ := F64TopPack.add_real_relative_top _ _ fDl' fneg hsl
  obtain ⟨-, eψh⟩ := F64TopPack.add_real_relative_top _ _ fDh' fRh hsh
  have hu : CodeLib.IEEE64.unitRoundoff64 = (1 / 2 ^ 53 : ℝ) := u_eq
  rw [hu, vneg] at eψl
  rw [hu] at eψh
  have Ll := nextDown_dist (fψl)
  have Lh := nextUp_dist (fψh)
  constructor
  · rw [el']
    set ψ := Wasm.IEEE64.add D.lo.toBits (-R.hi).toBits
    have t1 := abs_sub_le (value (nextDown ψ)) (value ψ) (c - Rv)
    have t2 := abs_sub_le (value ψ) (value D.lo.toBits + -Rv) (c - Rv)
    have t3 : |value D.lo.toBits + -Rv - (c - Rv)| = |value D.lo.toBits - c| := by ring_nf
    have t4 := abs_sub_le (value D.lo.toBits) (value φ) c
    have t5 := abs_sub_abs_le_abs_sub (value ψ) (value D.lo.toBits + -Rv)
    have t6 : |value D.lo.toBits + -Rv| ≤ |value D.lo.toBits - c| + |c| + Rv := by
      have := abs_add_le (value D.lo.toBits - c + c) (-Rv)
      rw [abs_neg, abs_of_nonneg hr0, sub_add_cancel] at this
      have := abs_add_le (value D.lo.toBits - c) c
      rw [sub_add_cancel] at this
      linarith
    have hca : 0 ≤ |c| := abs_nonneg c
    linarith
  · rw [eh']
    set ψ := Wasm.IEEE64.add D.hi.toBits R.hi.toBits
    have t1 := abs_sub_le (value (nextUp ψ)) (value ψ) (c + Rv)
    have t2 := abs_sub_le (value ψ) (value D.hi.toBits + Rv) (c + Rv)
    have t3 : |value D.hi.toBits + Rv - (c + Rv)| = |value D.hi.toBits - c| := by ring_nf
    have t4 := abs_sub_le (value D.hi.toBits) (value φ) c
    have t5 := abs_sub_abs_le_abs_sub (value ψ) (value D.hi.toBits + Rv)
    have t6 : |value D.hi.toBits + Rv| ≤ |value D.hi.toBits - c| + |c| + Rv := by
      have := abs_add_le (value D.hi.toBits - c + c) Rv
      rw [abs_of_nonneg hr0, sub_add_cancel] at this
      have := abs_add_le (value D.hi.toBits - c) c
      rw [sub_add_cancel] at this
      linarith
    have hca : 0 ≤ |c| := abs_nonneg c
    linarith

/-! ### The program -/

/-- The parts of `X_k/N` are at most the mass over `N` in magnitude. -/
theorem wordCoeff_le (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (k : ℤ) :
    |(wordCoeff xs (2 ^ m) k).re| ≤ mass xs / 2 ^ m ∧
      |(wordCoeff xs (2 ^ m) k).im| ≤ mass xs / 2 ^ m := by
  have hN0 : 0 < 2 ^ m := by positivity
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨pre, pim⟩ := wordCoeff_parts xs hN0 k
  simp only [Nat.cast_pow, Nat.cast_ofNat] at pre pim
  have hmass : ∑ j ∈ Finset.range (2 ^ m),
      (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) = mass xs := by
    rw [mass_pairs, ← hsz]; rfl
  have b1 : |∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j]!.toBits *
      Real.cos (2 * Real.pi * j * k / 2 ^ m) + value xs[2 * j + 1]!.toBits *
      Real.sin (2 * Real.pi * j * k / 2 ^ m))| ≤ mass xs := by
    rw [← hmass]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := Real.abs_cos_le_one (2 * Real.pi * j * k / 2 ^ m)
    have := Real.abs_sin_le_one (2 * Real.pi * j * k / 2 ^ m)
    nlinarith [abs_nonneg (value xs[2 * j]!.toBits), abs_nonneg (value xs[2 * j + 1]!.toBits)]
  have b2 : |∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j + 1]!.toBits *
      Real.cos (2 * Real.pi * j * k / 2 ^ m) - value xs[2 * j]!.toBits *
      Real.sin (2 * Real.pi * j * k / 2 ^ m))| ≤ mass xs := by
    rw [← hmass]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := Real.abs_cos_le_one (2 * Real.pi * j * k / 2 ^ m)
    have := Real.abs_sin_le_one (2 * Real.pi * j * k / 2 ^ m)
    nlinarith [abs_nonneg (value xs[2 * j]!.toBits), abs_nonneg (value xs[2 * j + 1]!.toBits)]
  rw [← pre] at b1
  rw [← pim] at b2
  rw [abs_mul, abs_of_pos hNpos, ← le_div_iff₀ hNpos] at b1 b2
  exact ⟨b1, b2⟩

/-- The final combination of `fftCoeffs_tight` for one end. -/
theorem end_final {e c X Rv E f rT Mv : ℝ} (hNf : 0 ≤ f) (hM0 : 0 ≤ Mv) (hr0 : 0 ≤ Rv)
    (he : |e - (c - Rv)| ≤ (|c| + Rv) / 2 ^ 49 + 1 / 2 ^ 1070 ∨
      |e - (c + Rv)| ≤ (|c| + Rv) / 2 ^ 49 + 1 / 2 ^ 1070)
    (hcX : |X - c| ≤ E) (hEf : E ≤ f) (hX : |X| ≤ Mv) (hR : Rv ≤ rT) {P : ℝ} (hP0 : 0 ≤ P)
    (hrT : rT ≤ (P + f) * (1 + 1 / 2 ^ 17) + Mv / 2 ^ 1000 + 1 / 2 ^ 950) :
    |e - X| ≤ (P + f + f) * (1 + 1 / 2 ^ 16) + Mv / 2 ^ 40 + 1 / 2 ^ 900 := by
  have hc : |c| ≤ |X| + E := by
    have := abs_sub_abs_le_abs_sub c X
    rw [abs_sub_comm] at hcX
    linarith
  have hd : |e - X| ≤ (|c| + Rv) / 2 ^ 49 + 1 / 2 ^ 1070 + E + Rv := by
    rcases he with he | he
    · have := abs_sub_le e (c - Rv) X
      have : |c - Rv - X| ≤ |X - c| + Rv := by
        rw [show c - Rv - X = -(X - c) - Rv by ring]
        have := abs_sub (-(X - c)) Rv
        rw [abs_neg, abs_of_nonneg hr0] at this
        exact this
      linarith
    · have := abs_sub_le e (c + Rv) X
      have : |c + Rv - X| ≤ |X - c| + Rv := by
        rw [show c + Rv - X = -(X - c) + Rv by ring]
        have := abs_add_le (-(X - c)) Rv
        rw [abs_neg, abs_of_nonneg hr0] at this
        exact this
      linarith
  have hR' := hR.trans hrT
  have hfP : 0 ≤ P + f := by linarith
  linarith

/-- On valid input of moderate magnitude, every end lies within `tightSlack` of the part of the
exact transform `X_(j-K)/N`, for arrays of fewer than `2^30` floats. -/
theorem fftCoeffs_tight (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 30) (hmod : ModerateBridge xs L K M2 eta) :
    TightBridge xs L K M2 eta (fftCoeffs xs L K M2 eta) := by
  have h0 := fftCoeffs_accepts xs L K M2 eta h hmod
  obtain ⟨hv, hM, hL, hM2, he⟩ := hmod
  have hok := (bridgeOk_iff (by omega)).mpr hv
  obtain ⟨⟨m, hm⟩, hf, fL, pL, fM, pM, fe, pe, hK⟩ := hv
  have hm28 : m ≤ 28 := by
    by_contra hc
    have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm28
  have hP : 0 < 2 ^ m := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hS0 : 0 ≤ mass xs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS : mass xs ≤ 2 ^ 500 := hM
  have hpairs : ∑ j ∈ Finset.range (2 ^ m),
      (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) = mass xs := by
    rw [mass_pairs, ← hm]; rfl
  obtain ⟨-, hsize, hk⟩ := Library.Numerics.Fourier.Fft.fft_error_of xs m hm hm28 hf
    (by rw [hpairs]; linarith [show (2 : ℝ) ^ 500 ≤ 2 ^ 1000 - 2 ^ 981 by norm_num])
  have hN : xs.size / 2 = 2 ^ m := by omega
  have hlog : Nat.log 2 (xs.size / 2) = m := by rw [hN]; exact Nat.log_pow (by norm_num) m
  set f := ((m : ℝ) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000) / 2 ^ m with hfdef
  have hf0 : 0 ≤ f := by positivity
  set P := value L.toBits ^ 2 * value M2.toBits / (3 * ((2 : ℝ) ^ m) ^ 2) + value eta.toBits
    with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hslack : tightSlack xs L M2 eta = (P + f + f) * (1 + 1 / 2 ^ 16) +
      mass xs / 2 ^ m / 2 ^ 40 + 1 / 2 ^ 900 := by
    unfold tightSlack bridgeRadius fftTerm
    rw [hlog, hN, hPdef, hfdef]
    push_cast
    ring
  unfold TightBridge
  rw [hslack, hN]
  unfold fftCoeffs fftCoeffsWith at h0 ⊢
  simp only [hok, ↓reduceIte] at h0 ⊢
  have hnN := half_toNat (xs := xs) (by omega)
  generalize xs.size.toUInt64 / 2 = n at hnN h0 ⊢
  have hn2 : n.toNat = 2 ^ m := by omega
  have hnE : n = UInt64.ofNat (2 ^ m) :=
    UInt64.toNat_inj.mp (by rw [hn2, Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)])
  have hlev : (levels n).toNat = m := by
    rw [hnE, Library.Numerics.Fourier.Fft.levels_pow m (by omega),
      Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)]
  have hc : (2 * K + 1).toNat = 2 * K.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  generalize hy : fftWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi xs = y at h0 ⊢
  have hyf : fft xs = y := hy
  rw [hyf] at hsize hk
  obtain ⟨fn, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n (by omega)
  have vn' : value n.toFloat.toBits = 2 ^ m := by
    have := abs_nonpos_iff.mp vn; rw [hn2] at this; push_cast at this; linarith
  have hn1 : 1 ≤ value n.toFloat.toBits := by rw [vn']; exact hN1
  have hRt := radiusI_tight xs L M2 eta m n (levels n) hm hm28 hn2 hlev hf fL pL hL fM pM hM2 fe pe
    he hS
  have hRe := radiusI_encloses xs (by omega) L M2 eta n (levels n) (by omega) (by omega)
  generalize hR : radiusI xs L M2 eta n (levels n) = R at hRt hRe h0 ⊢
  obtain ⟨hRs, -, fRh, -, bRh⟩ := hRt
  have hr0 : 0 ≤ value R.hi.toBits := by
    obtain ⟨-, -, -, -, hle⟩ := hRe hRs
    refine le_trans ?_ hle
    have : 0 ≤ ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| := hS0
    positivity
  set rT := (P + f) * (1 + 1 / 2 ^ 17) + mass xs / 2 ^ 1060 + 1 / 2 ^ 950 with hrT
  have hRv : value R.hi.toBits ≤ rT := by
    have := (abs_of_nonneg hr0).symm.le.trans bRh
    rw [hrT, hPdef, hfdef]
    linarith
  have hrT2 : rT ≤ 2 ^ 600 := by
    have hP1 : P ≤ 2 ^ 301 := by
      rw [hPdef]
      have h1 : value L.toBits ^ 2 * value M2.toBits ≤ 2 ^ 300 := by
        have := mul_le_mul (pow_le_pow_left₀ pL.le hL 2) hM2 pM (by positivity)
        rw [← pow_mul, ← pow_add] at this; exact this
      have h2 : value L.toBits ^ 2 * value M2.toBits / (3 * ((2 : ℝ) ^ m) ^ 2) ≤
          value L.toBits ^ 2 * value M2.toBits :=
        div_le_self (by positivity) (by nlinarith)
      linarith [show (2 : ℝ) ^ 300 + 2 ^ 100 ≤ 2 ^ 301 by norm_num]
    have hf1 : f ≤ 2 ^ 501 := by
      rw [hfdef]
      have : (m : ℝ) ≤ 28 := by exact_mod_cast hm28
      have h1 : (m : ℝ) * (5 / 2 ^ 49) * mass xs ≤ 28 * (5 / 2 ^ 49) * 2 ^ 500 :=
        mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hS hS0 (by positivity)
      have h2 : ((m : ℝ) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000) / 2 ^ m ≤
          (m : ℝ) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000 := div_le_self (by positivity) hN1
      linarith [show (28 : ℝ) * (5 / 2 ^ 49) * 2 ^ 500 + 1 / 2 ^ 1000 ≤ 2 ^ 501 by norm_num]
    have h3 : (P + f) * (1 + 1 / 2 ^ 17) ≤ (2 ^ 301 + 2 ^ 501) * (1 + 1 / 2 ^ 17) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : mass xs / 2 ^ 1060 ≤ 2 ^ 500 / 2 ^ 1060 :=
      div_le_div_of_nonneg_right hS (by positivity)
    rw [hrT]
    linarith [show (2 ^ 301 + 2 ^ 501 : ℝ) * (1 + 1 / 2 ^ 17) + 2 ^ 500 / 2 ^ 1060 + 1 / 2 ^ 950 ≤
      2 ^ 600 by norm_num]
  have hcond : (y.size.toUInt64 == 2 * n && R.status == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨UInt64.toNat_inj.mp ?_, hRs⟩
    rw [size_toUInt64 y (by omega), UInt64.toNat_mul, hn2, hsize]
    simp only [UInt64.reduceToNat]
    omega
  simp only [hcond, ↓reduceIte] at h0 ⊢
  split
  swap
  · rename_i hl
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h0
    exact absurd h0 (by decide)
  rename_i hloop
  rw [loop_and_iff, hc] at hloop
  intro j hj
  obtain ⟨hi, h2i, h2i1, q, hq⟩ := slot_spec (n := n) (K := K) (j := j) (by omega) (by omega)
    (by omega) hj
  have hj' : (UInt64.ofNat j).toNat = j := Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)
  have hjc : j < (2 * K + 1).toNat := by omega
  have hst := hloop j hj
  simp only [build_get hjc, hj', h2i, h2i1, Bool.and_eq_true, beq_iff_eq] at hst ⊢
  set i := (slot n K (UInt64.ofNat j)).toNat
  obtain ⟨⟨f1, e1⟩, ⟨f2, e2⟩⟩ := hk i (by omega)
  rw [hpairs] at e1 e2
  have hE : (m : ℝ) * (5 / 2 ^ 49) * mass xs + 2 ^ m / 2 ^ 1072 ≤ f * 2 ^ m := by
    rw [hfdef, div_mul_cancel₀ _ (by positivity)]
    linarith [tiny_le (m := m) (by omega)]
  obtain ⟨w1, w2⟩ := slot_word (xs := xs) (k := (j : ℤ) - K.toNat) (q := q)
    (by rw [hq, hn2]; push_cast; ring) e1 e2
  obtain ⟨X1, X2⟩ := wordCoeff_le xs m hm ((j : ℤ) - K.toNat)
  have hEN : ((m : ℝ) * (5 / 2 ^ 49) * mass xs + 2 ^ m / 2 ^ 1072) / 2 ^ m ≤ f := by
    rw [div_le_iff₀ (by positivity)]; exact hE
  have hXM : mass xs / 2 ^ m ≤ mass xs := div_le_self hS0 hN1
  have hMN0 : 0 ≤ mass xs / 2 ^ m := by positivity
  have hrT' : rT ≤ (P + f) * (1 + 1 / 2 ^ 17) + mass xs / 2 ^ m / 2 ^ 1000 + 1 / 2 ^ 950 := by
    rw [hrT]
    have : mass xs / 2 ^ 1060 ≤ mass xs / 2 ^ m / 2 ^ 1000 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ^ m * 2 ^ 1000 ≤ 2 ^ 1060 := by
        calc (2 : ℝ) ^ m * 2 ^ 1000 ≤ 2 ^ 28 * 2 ^ 1000 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm28) (by positivity)
          _ ≤ 2 ^ 1060 := by norm_num
      exact mul_le_mul_of_nonneg_left this hS0
    linarith
  have hf500 : f ≤ 2 ^ 501 := by
    rw [hfdef]
    have : (m : ℝ) ≤ 28 := by exact_mod_cast hm28
    have h1 : (m : ℝ) * (5 / 2 ^ 49) * mass xs ≤ 28 * (5 / 2 ^ 49) * 2 ^ 500 :=
      mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hS hS0 (by positivity)
    have h2 : ((m : ℝ) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000) / 2 ^ m ≤
        (m : ℝ) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000 := div_le_self (by positivity) hN1
    linarith [show (28 : ℝ) * (5 / 2 ^ 49) * 2 ^ 500 + 1 / 2 ^ 1000 ≤ 2 ^ 501 by norm_num]
  set X := wordCoeff xs (2 ^ m) ((j : ℤ) - K.toNat)
  have hc1 : |value y[2 * i]!.toBits / 2 ^ m| ≤ 2 ^ 600 := by
    have := abs_sub_abs_le_abs_sub (value y[2 * i]!.toBits / 2 ^ m) X.re
    rw [abs_sub_comm] at this
    linarith [show (2 : ℝ) ^ 500 + 2 ^ 501 + 2 ^ 501 ≤ 2 ^ 600 by norm_num]
  have hc2 : |value y[2 * i + 1]!.toBits / 2 ^ m| ≤ 2 ^ 600 := by
    have := abs_sub_abs_le_abs_sub (value y[2 * i + 1]!.toBits / 2 ^ m) X.im
    rw [abs_sub_comm] at this
    linarith [show (2 : ℝ) ^ 500 + 2 ^ 501 + 2 ^ 501 ≤ 2 ^ 600 by norm_num]
  have t1 := entry_tight fRh hr0 (hRv.trans hrT2) f1 fn hn1 (by rw [vn']; exact hc1) hst.1
  have t2 := entry_tight fRh hr0 (hRv.trans hrT2) f2 fn hn1 (by rw [vn']; exact hc2) hst.2
  rw [vn'] at t1 t2
  exact ⟨end_final hf0 hMN0 hr0 (Or.inl t1.1) w1 hEN X1 hRv hP0 hrT',
    end_final hf0 hMN0 hr0 (Or.inr t1.2) w1 hEN X1 hRv hP0 hrT',
    end_final hf0 hMN0 hr0 (Or.inl t2.1) w2 hEN X2 hRv hP0 hrT',
    end_final hf0 hMN0 hr0 (Or.inr t2.2) w2 hEN X2 hRv hP0 hrT'⟩

/-! ### The relation -/

/-- `fftCoeffs` meets `BridgeSpec` on arrays of fewer than `2^30` floats. -/
theorem fftCoeffs_spec (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 30) : BridgeSpec xs L K M2 eta (fftCoeffs xs L K M2 eta) :=
  ⟨fftCoeffs_sound xs L K M2 eta h, fun hm =>
    ⟨fftCoeffs_accepts xs L K M2 eta h hm, fftCoeffs_tight xs L K M2 eta h hm⟩⟩

end Library.Numerics.Fourier.Bridge
