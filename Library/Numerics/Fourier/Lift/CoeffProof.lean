module

public import Library.Numerics.Fourier.Lift.JetProof
public import Library.Numerics.Fourier.Bridge.Tight

@[expose] public section

/-!
The coefficients against `LiftCoeffsSpec`, and the equation of the calculation.  The cell of node `j`
encloses `j/N` (`nodeCell_encloses`); an accepted node gives for each channel a finite sample and a
finite width bound with `|sample - field p c (j/N)| ≤ width` (`nodeVal_near`), from
`liftJet_spec` at `j/N`; the samples hold these lower ends at the even positions and 0 at the odd
ones (`samplesOf_even`, `samplesOf_odd`); `etaOf` bounds every width (`etaOf_ge`); and `m2I`
encloses `m2Bound p c` (`m2I_encloses`).  Then `field_admissible` and the samples' distances give
the premises of the bridge's `fftCoeffs_spec` for each channel, whose result `liftCoeffs`
concatenates (`concat4_get`).  `liftCoeffs_invalid`, `liftCoeffs_failed`, and `liftCoeffs_result`
state the result of each case of the calculation in terms of the exported `liftJet` and the
bridge's `fftCoeffs`.
-/

namespace Library.Numerics.Fourier.Lift

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Interval.Cells (size_word idx)
open Library.Numerics.Polynomial (encloses_point)
open Library.Numerics.Integration.Fourier (Coefficients)
open Library.Numerics.Fourier.Bridge (BridgeSpec BridgeSound SamplesNear ValidBridge sample coeffC
  fftCoeffs fftCoeffs_spec)
open LeanExe.Dialect

set_option exponentiation.threshold 4096

/-! ### The input check -/

theorem validN_iff (N : UInt64) : validN N = true ↔ ValidN N := by
  unfold validN ValidN
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc, ← UInt64.toNat_inj, UInt64.reduceToNat]
  generalize N.toNat = n
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h) <;> subst h
    exacts [⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩,
      ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩,
      ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩]
  · rintro ⟨m, h5, h16, rfl⟩
    interval_cases m <;> simp

theorem ValidN.bounds {N : UInt64} (h : ValidN N) : 32 ≤ N.toNat ∧ N.toNat ≤ 65536 := by
  obtain ⟨m, h5, h16, hN⟩ := h
  rw [hN]
  exact ⟨by calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h5,
    by calc 2 ^ m ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) h16
      _ = 65536 := by norm_num⟩

theorem liftOk_iff {p : Array Float} (hp : p.size < 2 ^ 63) (N : UInt64) :
    (paramsOk p && validN N) = true ↔ ValidLift p N := by
  rw [Bool.and_eq_true, paramsOk_iff hp, validN_iff]
  rfl

/-! ### The nodes -/

theorem toFloat_value (n : UInt64) (hn : n.toNat ≤ 2 ^ 53) : value n.toFloat.toBits = n.toNat := by
  obtain ⟨_, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n hn
  have := abs_nonpos_iff.mp vn
  linarith

theorem nodeCell_encloses (N j : UInt64) (hN : N.toNat ≤ 2 ^ 53) (hj : j.toNat ≤ 2 ^ 53) :
    Encloses (nodeCell N j) ((j.toNat : ℝ) / N.toNat) := by
  unfold nodeCell
  have ej : Encloses (point j.toFloat) (j.toNat : ℝ) := by
    have := encloses_point j.toFloat; rwa [toFloat_value j hj] at this
  have eN : Encloses (point N.toFloat) (N.toNat : ℝ) := by
    have := encloses_point N.toFloat; rwa [toFloat_value N hN] at this
  exact encloses_div ej eN

theorem widthI_encloses (lo hi : Float) :
    Encloses (widthI lo hi) (value hi.toBits - value lo.toBits) :=
  encloses_sub (encloses_point hi) (encloses_point lo)

/-- An accepted jet vector of the channels at a point `x` of the cell gives each channel's lower
end as a sample within the upper end of `widthI` of `field p c x`. -/
theorem channel_near {p : Array Float} {Z : JetVec} {a b x : ℝ}
    (hfin : ∀ xs ∈ [Z.vlo, Z.vhi, Z.d1lo, Z.d1hi, Z.d2lo, Z.d2hi],
      xs.size = 4 ∧ ∀ i < 4, Finite xs[i]!.toBits)
    (hbox : JetBox 4 Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi a b fun x c => field p c x)
    (hx : x ∈ Icc a b) (c : ℕ) (hc : c < 4) (he : (widthI Z.vlo[c]! Z.vhi[c]!).status = 0) :
    Finite Z.vlo[c]!.toBits ∧ Finite (widthI Z.vlo[c]! Z.vhi[c]!).hi.toBits ∧
      |value Z.vlo[c]!.toBits - field p c x| ≤ value (widthI Z.vlo[c]! Z.vhi[c]!).hi.toBits := by
  obtain ⟨z₁, z₂, hz⟩ := hbox
  obtain ⟨-, -, c0, -, -⟩ := hz x hx
  have hl := c0.1 ⟨c, hc⟩
  have hh := c0.2 ⟨c, hc⟩
  simp only [vec] at hl hh
  obtain ⟨-, -, fhi, -, hw⟩ := widthI_encloses Z.vlo[c]! Z.vhi[c]! he
  refine ⟨((hfin Z.vlo (by simp)).2 c hc), fhi, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

theorem liftJet_eq' (p : Array Float) (a b : Float) :
    liftJetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p a b =
      liftJet p a b := rfl

/-- An accepted node gives, for every channel, a finite sample and a finite width bound with
`|sample - field p c (j/N)| ≤ width`. -/
theorem nodeVal_near {p : Array Float} (hp : p.size < 2 ^ 63) {N j : UInt64}
    (hN : N.toNat ≤ 2 ^ 53) (hj : j.toNat ≤ 2 ^ 53)
    (h : (nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      p N j).status = 0) (c : ℕ) (hc : c < 4) :
    Finite ((nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        p N j).low (UInt64.ofNat c)).toBits ∧
      Finite ((nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        p N j).width (UInt64.ofNat c)).toBits ∧
      |value ((nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        p N j).low (UInt64.ofNat c)).toBits - field p c ((j.toNat : ℝ) / N.toNat)| ≤
        value ((nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          p N j).width (UInt64.ofNat c)).toBits := by
  have hX := nodeCell_encloses N j hN hj
  dsimp only [nodeVal] at h ⊢
  rw [liftJet_eq'] at h ⊢
  generalize nodeCell N j = X at hX h ⊢
  by_cases h1 : (X.status == 0) = true
  swap
  · rw [ite_eq_right h1] at h; exact absurd h (by decide)
  rw [ite_eq_left h1] at h ⊢
  have hX0 : X.status = 0 := beq_iff_eq.mp h1
  obtain ⟨-, -, -, xl, xh⟩ := hX hX0
  have hspec := liftJet_spec p X.lo X.hi hp
  generalize liftJet p X.lo X.hi = Z at hspec h ⊢
  by_cases h2 : (Z.status == 0) = true
  swap
  · rw [ite_eq_right h2] at h; exact absurd h (by decide)
  rw [ite_eq_left h2] at h ⊢
  have hZ0 : Z.status = 0 := beq_iff_eq.mp h2
  obtain ⟨hfin, -, hbox⟩ := hspec.2.2.2 hZ0
  have hx : ((j.toNat : ℝ) / N.toNat) ∈ Icc (value X.lo.toBits) (value X.hi.toBits) := ⟨xl, xh⟩
  simp only [UInt64.reduceToNat] at h ⊢
  split_ifs at h ⊢ with h3
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := h3
    have n0 := channel_near hfin hbox hx 0 (by norm_num) e0
    have n1 := channel_near hfin hbox hx 1 (by norm_num) e1
    have n2 := channel_near hfin hbox hx 2 (by norm_num) e2
    have n3 := channel_near hfin hbox hx 3 (by norm_num) e3
    interval_cases c
    · exact n0
    · exact n1
    · exact n2
    · exact n3
  · exact absurd h (by decide)

theorem nodes_get (p : Array Float) (N : UInt64) {j : ℕ} (hj : j < N.toNat) :
    (nodes p N)[j]! = nodeVal Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p N (UInt64.ofNat j) :=
  build_get hj

theorem nodesOk_iff (vals : Array NodeVal) (N : UInt64) :
    nodesOk vals N = true ↔ ∀ j < N.toNat, vals[j]!.status = 0 := by
  unfold nodesOk
  rw [loop_and_iff]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [idx (by have := UInt64.toNat_lt N; omega), beq_iff_eq]

/-! ### Samples, widths, and the estimate -/

theorem two_mul_toNat {N : UInt64} (hN : N.toNat ≤ 65536) : (2 * N).toNat = 2 * N.toNat := by
  simp only [UInt64.toNat_mul, UInt64.reduceToNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem samplesOf_size (vals : Array NodeVal) {N : UInt64} (c : UInt64) (hN : N.toNat ≤ 65536) :
    (samplesOf vals N c).size = 2 * N.toNat := by
  unfold samplesOf
  rw [build_size, two_mul_toNat hN]

theorem samplesOf_even (vals : Array NodeVal) {N : UInt64} (c : UInt64) (hN : N.toNat ≤ 65536)
    {j : ℕ} (hj : j < N.toNat) : (samplesOf vals N c)[2 * j]! = vals[j]!.low c := by
  unfold samplesOf
  rw [build_get (by rw [two_mul_toNat hN]; omega)]
  have e : (UInt64.ofNat (2 * j)).toNat = 2 * j := idx (by omega)
  have hm : (UInt64.ofNat (2 * j) % 2 == 0) = true := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, e]
    simp
  rw [ite_eq_left hm, UInt64.toNat_div, e]
  simp

theorem samplesOf_odd (vals : Array NodeVal) {N : UInt64} (c : UInt64) (hN : N.toNat ≤ 65536)
    {j : ℕ} (hj : j < N.toNat) : (samplesOf vals N c)[2 * j + 1]! = 0.0 := by
  unfold samplesOf
  rw [build_get (by rw [two_mul_toNat hN]; omega)]
  have e : (UInt64.ofNat (2 * j + 1)).toNat = 2 * j + 1 := idx (by omega)
  have hm : ¬(UInt64.ofNat (2 * j + 1) % 2 == 0) = true := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, e]
    simp
  rw [ite_eq_right hm]

theorem etaOf_ge (vals : Array NodeVal) (N c : UInt64)
    (hf : ∀ j < N.toNat, Finite (vals[j]!.width c).toBits) :
    Finite (etaOf vals N c).toBits ∧
      ∀ j < N.toNat, value (vals[j]!.width c).toBits ≤ value (etaOf vals N c).toBits := by
  unfold etaOf
  refine loop_induction
    (P := fun k (e : Float) => CodeLib.IEEE64.Finite e.toBits ∧
      ∀ j < k, value (vals[j]!.width c).toBits ≤ value e.toBits)
    ⟨zero_lit_value.1, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  intro k e hk ⟨fe, he⟩
  dsimp only
  rw [idx (by have := UInt64.toNat_lt N; omega)]
  have fw := hf k hk
  by_cases hlt : e < vals[k]!.width c
  · rw [ite_eq_left hlt]
    have hv := (lt_iff_value fe fw).mp hlt
    refine ⟨fw, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact (he j h).trans hv.le
    · subst h; exact le_rfl
  · rw [ite_eq_right hlt]
    have hv : value (vals[k]!.width c).toBits ≤ value e.toBits :=
      not_lt.mp fun h => hlt ((lt_iff_value fe fw).mpr h)
    refine ⟨fe, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact he j h
    · subst h; exact hv

theorem lit120_value : value (120.0 : Float).toBits = 120 := by
  have hb : (120.0 : Float).toBits = 0x405E000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x405E000000000000 = 120 * 2 ^ 1074 := by decide +kernel
  simp only [value, hb, hs]; push_cast; norm_num

theorem lit320_value : value (320.0 : Float).toBits = 320 := by
  have hb : (320.0 : Float).toBits = 0x4074000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4074000000000000 = 320 * 2 ^ 1074 := by decide +kernel
  simp only [value, hb, hs]; push_cast; norm_num

/-- `m2I` encloses the lifting estimate of channel `c`. -/
theorem m2I_encloses (p : Array Float) (c : ℕ) (hc : c < 4) :
    Encloses (m2I p (UInt64.ofNat c)) (m2Bound p c) := by
  have e120 : Encloses (point 120.0) 120 := by
    have := encloses_point (120.0 : Float); rwa [lit120_value] at this
  have e320 : Encloses (point 320.0) 320 := by
    have := encloses_point (320.0 : Float); rwa [lit320_value] at this
  have h := loop_induction (n := 8) (init := point 0.0)
    (f := fun j acc =>
      let w := point p[j.toNat]!
      add acc (mul (abs (point p[(16 + 8 * UInt64.ofNat c + j).toNat]!))
        (add (mul (point 120.0) (abs w)) (mul (point 320.0) (sq w)))))
    (fun k acc => Encloses acc (∑ j ∈ Finset.range k, |word p (16 + 8 * c + j)| *
      (120 * |word p j| + 320 * (word p j * word p j))))
    (by
      have := encloses_point (0.0 : Float)
      rw [zero_lit_value.2] at this
      simpa using this)
    (by
      intro k acc hk hacc
      have hk' : k < 8 := hk
      have ik : (UInt64.ofNat k).toNat = k := idx (by omega)
      have iw : (16 + 8 * UInt64.ofNat c + UInt64.ofNat k).toNat = 16 + 8 * c + k := by
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, idx (by omega), ik]
        simp only [UInt64.reduceToNat]
        omega
      dsimp only
      rw [Finset.sum_range_succ, ik, iw]
      exact encloses_add hacc (encloses_mul (encloses_abs (encloses_point _))
        (encloses_add (encloses_mul e120 (encloses_abs (encloses_point _)))
          (encloses_mul e320 (encloses_sq (encloses_point _))))))
  have e : m2Bound p c = ∑ j ∈ Finset.range 8, |word p (16 + 8 * c + j)| *
      (120 * |word p j| + 320 * (word p j * word p j)) := by
    unfold m2Bound
    rw [Fin.sum_univ_eq_sum_range (fun j => |word p (16 + 8 * c + j)| *
      (120 * |word p j| + 320 * |word p j| ^ 2)) 8]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq_abs, pow_two]
  rw [e]
  exact h

/-! ### The channels -/

theorem channelCoeffs_eq (p : Array Float) (vals : Array NodeVal) (N c : UInt64) :
    channelCoeffs Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p vals
      N c =
      if (m2I p c).status == 0 then fftCoeffs (samplesOf vals N c) 1.0 16 (m2I p c).hi
        (etaOf vals N c)
      else ⟨1, #[], #[], #[], #[]⟩ := rfl

/-- **One channel.**  When every node is accepted, a result of status 0 of channel `c` comes from
the bridge with samples within `η` of the channel and an estimate at least the lifting estimate,
and its entries contain the channel's coefficients. -/
theorem channel_from {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64} (hN : ValidN N)
    (hok : ∀ j < N.toNat, (nodes p N)[j]!.status = 0) (c : ℕ) (hc : c < 4)
    (h0 : (channelResult p N (UInt64.ofNat c)).status = 0) :
    channelResult p N (UInt64.ofNat c) =
        fftCoeffs (channelSamples p N c) 1.0 16 (channelM2 p c) (channelEta p N c) ∧
      (channelSamples p N c).size = 2 * N.toNat ∧ m2Bound p c ≤ value (channelM2 p c).toBits ∧
      SamplesNear (channelSamples p N c) 1.0 (channelEta p N c) (fun x => (field p c x : ℂ)) ∧
      BridgeSpec (channelSamples p N c) 1.0 16 (channelM2 p c) (channelEta p N c)
        (channelResult p N (UInt64.ofNat c)) := by
  obtain ⟨hN32, hN16⟩ := hN.bounds
  unfold channelResult at h0
  unfold channelResult channelSamples channelM2 channelEta
  rw [channelCoeffs_eq] at h0 ⊢
  by_cases hm : ((m2I p (UInt64.ofNat c)).status == 0) = true
  swap
  · rw [ite_eq_right hm] at h0; exact absurd h0 (by decide)
  rw [ite_eq_left hm] at h0 ⊢
  have hM := m2I_encloses p c hc (beq_iff_eq.mp hm)
  set vals := nodes p N
  set xs := samplesOf vals N (UInt64.ofNat c)
  have hsz := samplesOf_size vals (UInt64.ofNat c) hN16
  have near : ∀ j < N.toNat, Finite (vals[j]!.low (UInt64.ofNat c)).toBits ∧
      Finite (vals[j]!.width (UInt64.ofNat c)).toBits ∧
      |value (vals[j]!.low (UInt64.ofNat c)).toBits - field p c ((j : ℝ) / N.toNat)| ≤
        value (vals[j]!.width (UInt64.ofNat c)).toBits := by
    intro j hj
    have hs := hok j hj
    rw [nodes_get p N hj] at hs ⊢
    have := nodeVal_near hp (N := N) (j := UInt64.ofNat j) (by omega)
      (by rw [idx (by omega)]; omega) hs c hc
    rwa [idx (by omega)] at this
  obtain ⟨-, hη⟩ := etaOf_ge vals N (UInt64.ofNat c) fun j hj => (near j hj).2.1
  refine ⟨rfl, hsz, hM.2.2.2.2, fun j hj => ?_, fftCoeffs_spec _ _ _ _ _ (by rw [hsz]; omega)⟩
  rw [hsz] at hj
  have hj' : j < N.toNat := by omega
  have hdiv : (2 * N.toNat) / 2 = N.toNat := by omega
  rw [hsz, hdiv]
  unfold sample
  rw [samplesOf_even vals _ hN16 hj', samplesOf_odd vals _ hN16 hj', zero_lit_value.2,
    one_value.2, mul_one]
  have e : (⟨value (vals[j]!.low (UInt64.ofNat c)).toBits, 0⟩ : ℂ) -
      ((field p c ((j : ℝ) / N.toNat) : ℝ) : ℂ) =
      ((value (vals[j]!.low (UInt64.ofNat c)).toBits - field p c ((j : ℝ) / N.toNat) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact (near j hj').2.2.trans (hη j hj')

/-! ### The program's own inputs of the bridge -/

/-- An accepted node has an accepted cell and accepted jets, and its sample and width bound of
channel `c` are the lower end of the channel's value interval and the upper end of `widthI` of that
interval. -/
theorem nodeVal_struct {p : Array Float} {N j : UInt64}
    (h : (nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      p N j).status = 0) (c : ℕ) (hc : c < 4) :
    (nodeCell N j).status = 0 ∧
      (liftJet p (nodeCell N j).lo (nodeCell N j).hi).status = 0 ∧
      (nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        p N j).low (UInt64.ofNat c) = (liftJet p (nodeCell N j).lo (nodeCell N j).hi).vlo[c]! ∧
      (nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        p N j).width (UInt64.ofNat c) =
        (widthI (liftJet p (nodeCell N j).lo (nodeCell N j).hi).vlo[c]!
          (liftJet p (nodeCell N j).lo (nodeCell N j).hi).vhi[c]!).hi ∧
      (widthI (liftJet p (nodeCell N j).lo (nodeCell N j).hi).vlo[c]!
        (liftJet p (nodeCell N j).lo (nodeCell N j).hi).vhi[c]!).status = 0 := by
  dsimp only [nodeVal] at h ⊢
  rw [liftJet_eq'] at h ⊢
  generalize nodeCell N j = X at h ⊢
  by_cases h1 : (X.status == 0) = true
  swap
  · rw [ite_eq_right h1] at h; exact absurd h (by decide)
  rw [ite_eq_left h1] at h ⊢
  generalize liftJet p X.lo X.hi = Z at h ⊢
  by_cases h2 : (Z.status == 0) = true
  swap
  · rw [ite_eq_right h2] at h; exact absurd h (by decide)
  rw [ite_eq_left h2] at h ⊢
  simp only [UInt64.reduceToNat] at h ⊢
  split_ifs at h ⊢ with h3
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := h3
    refine ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, ?_, ?_, ?_⟩ <;> interval_cases c <;>
      first | rfl | assumption
  · exact absurd h (by decide)

/-- When every width bound is finite and nonnegative, `etaOf` equals one of them in value. -/
theorem etaOf_attained (vals : Array NodeVal) (N c : UInt64) (hN : 0 < N.toNat)
    (hf : ∀ j < N.toNat, Finite (vals[j]!.width c).toBits ∧
      0 ≤ value (vals[j]!.width c).toBits) :
    ∃ j < N.toNat, value (etaOf vals N c).toBits = value (vals[j]!.width c).toBits := by
  have h := loop_induction (n := N) (init := (0.0 : Float))
    (f := fun j e =>
      let w := vals[j.toNat]!.width c
      if e < w then w else e)
    (fun k (e : Float) => CodeLib.IEEE64.Finite e.toBits ∧ (k = 0 → value e.toBits = 0) ∧
      (0 < k → ∃ i < k, value e.toBits = value (vals[i]!.width c).toBits))
    ⟨zero_lit_value.1, fun _ => zero_lit_value.2, fun h => absurd h (Nat.lt_irrefl 0)⟩
    (by
      intro k e hk ⟨fe, h0, hpos⟩
      dsimp only
      rw [idx (by have := UInt64.toNat_lt N; omega)]
      obtain ⟨fw, nw⟩ := hf k hk
      by_cases hlt : e < vals[k]!.width c
      · rw [ite_eq_left hlt]
        exact ⟨fw, fun h => absurd h (Nat.succ_ne_zero k), fun _ => ⟨k, Nat.lt_succ_self k, rfl⟩⟩
      · rw [ite_eq_right hlt]
        refine ⟨fe, fun h => absurd h (Nat.succ_ne_zero k), fun _ => ?_⟩
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          have hv : value (vals[0]!.width c).toBits ≤ value e.toBits :=
            not_lt.mp fun h => hlt ((lt_iff_value fe fw).mpr h)
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          rw [h0 rfl] at hv ⊢
          linarith
        · obtain ⟨i, hi, he⟩ := hpos hk0
          exact ⟨i, by omega, he⟩)
  exact h.2.2 hN

/-- **The channel's inputs of the bridge.**  When every node is accepted and channel `c`'s result has
status 0, the channel meets `ChannelFrom` for every result whose entries are the channel's. -/
theorem channelFrom_holds {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64} (hN : ValidN N)
    (hok : ∀ j < N.toNat, (nodes p N)[j]!.status = 0) (c : ℕ) (hc : c < 4)
    (h0 : (channelResult p N (UInt64.ofNat c)).status = 0) (r : Coefficients)
    (hr : ∀ i < 33, r.relo[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).relo[i]! ∧
      r.rehi[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).rehi[i]! ∧
      r.imlo[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).imlo[i]! ∧
      r.imhi[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).imhi[i]!) :
    ChannelFrom p N r c := by
  obtain ⟨hN32, hN16⟩ := hN.bounds
  obtain ⟨heq', hss, hM, hS, hB⟩ := channel_from hp hN hok c hc h0
  have struct : ∀ j < N.toNat, (nodeCell N (UInt64.ofNat j)).status = 0 ∧
      (nodeJet p N j).status = 0 ∧
      (nodes p N)[j]!.low (UInt64.ofNat c) = (nodeJet p N j).vlo[c]! ∧
      (nodes p N)[j]!.width (UInt64.ofNat c) =
        (widthI (nodeJet p N j).vlo[c]! (nodeJet p N j).vhi[c]!).hi ∧
      (widthI (nodeJet p N j).vlo[c]! (nodeJet p N j).vhi[c]!).status = 0 := by
    intro j hj
    have hs := hok j hj
    rw [nodes_get p N hj] at hs ⊢
    exact nodeVal_struct hs c hc
  have near : ∀ j < N.toNat, Finite ((nodes p N)[j]!.width (UInt64.ofNat c)).toBits ∧
      0 ≤ value ((nodes p N)[j]!.width (UInt64.ofNat c)).toBits := by
    intro j hj
    have hs := hok j hj
    rw [nodes_get p N hj] at hs ⊢
    obtain ⟨-, fw, hw⟩ := nodeVal_near hp (N := N) (j := UInt64.ofNat j) (by omega)
      (by rw [idx (by omega)]; omega) hs c hc
    exact ⟨fw, (abs_nonneg _).trans hw⟩
  obtain ⟨-, hge⟩ := etaOf_ge (nodes p N) N (UInt64.ofNat c) fun j hj => (near j hj).1
  obtain ⟨j0, hj0, hat⟩ := etaOf_attained (nodes p N) N (UInt64.ofNat c) (by omega) near
  refine ⟨fun j hj => ⟨(struct j hj).1, (struct j hj).2.1, ?_, ?_, (struct j hj).2.2.2.2, ?_⟩,
    ⟨j0, hj0, ?_⟩, hss, ?_, ?_, heq', ?_, h0, hr⟩
  · unfold channelSamples
    rw [samplesOf_even _ _ hN16 hj, (struct j hj).2.2.1]
  · unfold channelSamples
    rw [samplesOf_odd _ _ hN16 hj]
  · have := hge j hj
    rwa [(struct j hj).2.2.2.1] at this
  · unfold channelEta
    rw [hat, (struct j0 hj0).2.2.2.1]
  · exact hM
  · exact hS
  · exact hB

/-! ### The bridge's validity -/

/-- **The bridge's input check.**  For every valid `N`, the powers of two from 32 to 65,536 among
them `N = 32`, where `2K ≤ N` holds with equality for `K = 16`, channel `c`'s samples, `M₂`, and `η`
meet `ValidBridge` once every node and the channel's estimate are accepted, so the bridge never
reports invalid input to `liftCoeffs`. -/
theorem channel_validBridge {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64} (hN : ValidN N)
    (hok : ∀ j < N.toNat, (nodes p N)[j]!.status = 0) (c : ℕ) (hc : c < 4)
    (hm : (m2I p (UInt64.ofNat c)).status = 0) :
    ValidBridge (channelSamples p N c) 1.0 16 (channelM2 p c) (channelEta p N c) := by
  obtain ⟨hN32, hN16⟩ := hN.bounds
  obtain ⟨m, -, -, hNm⟩ := hN
  have hss : (channelSamples p N c).size = 2 * N.toNat :=
    samplesOf_size (nodes p N) (UInt64.ofNat c) hN16
  have near : ∀ j < N.toNat, Finite ((nodes p N)[j]!.low (UInt64.ofNat c)).toBits ∧
      Finite ((nodes p N)[j]!.width (UInt64.ofNat c)).toBits ∧
      0 ≤ value ((nodes p N)[j]!.width (UInt64.ofNat c)).toBits := by
    intro j hj
    have hs := hok j hj
    rw [nodes_get p N hj] at hs ⊢
    obtain ⟨fl, fw, hw⟩ := nodeVal_near hp (N := N) (j := UInt64.ofNat j) (by omega)
      (by rw [idx (by omega)]; omega) hs c hc
    exact ⟨fl, fw, (abs_nonneg _).trans hw⟩
  obtain ⟨fe, hge⟩ := etaOf_ge (nodes p N) N (UInt64.ofNat c) fun j hj => (near j hj).2.1
  have hM := m2I_encloses p c hc hm
  refine ⟨⟨m, by rw [hss, hNm]⟩, fun v hv => ?_, one_value.1, by rw [one_value.2]; norm_num,
    hM.2.2.1, (field_nonneg_bound p c).trans hM.2.2.2.2, fe,
    (near 0 (by omega)).2.2.trans (hge 0 (by omega)), ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    rw [← getElem!_pos (channelSamples p N c) i hi]
    rw [hss] at hi
    unfold channelSamples
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [samplesOf_even _ _ hN16 (by omega)]
      exact (near j (by omega)).1
    · rw [samplesOf_odd _ _ hN16 (by omega)]
      exact zero_lit_value.1
  · rw [hss]
    simp only [UInt64.reduceToNat]
    omega

theorem validN_32 : ValidN 32 := ⟨5, by norm_num, by norm_num, rfl⟩

/-- `channel_validBridge` at `N = 32`. -/
theorem channel_validBridge_32 {p : Array Float} (hp : p.size < 2 ^ 63)
    (hok : ∀ j < 32, (nodes p 32)[j]!.status = 0) (c : ℕ) (hc : c < 4)
    (hm : (m2I p (UInt64.ofNat c)).status = 0) :
    ValidBridge (channelSamples p 32 c) 1.0 16 (channelM2 p c) (channelEta p 32 c) :=
  channel_validBridge hp validN_32 hok c hc hm

/-! ### The result -/

theorem concat4_get (a b c d : Array Float) (k : ℕ) (hk : k < 4) (i : ℕ) (hi : i < 33) :
    (concat4 a b c d)[33 * k + i]! = (if k = 0 then a else if k = 1 then b else if k = 2 then c
      else d)[i]! := by
  unfold concat4
  rw [build_get (by simp; omega)]
  have e : (UInt64.ofNat (33 * k + i)).toNat = 33 * k + i := idx (by omega)
  interval_cases k
  · have h1 : UInt64.ofNat (33 * 0 + i) < 33 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    simp only [h1, ↓reduceIte]
    rw [e]; simp
  · have h1 : ¬UInt64.ofNat (33 * 1 + i) < 33 := by rw [UInt64.lt_iff_toNat_lt, e]; simp
    have h2 : UInt64.ofNat (33 * 1 + i) < 66 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    simp only [h1, h2, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e]; simp
  · have h1 : ¬UInt64.ofNat (33 * 2 + i) < 33 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    have h2 : ¬UInt64.ofNat (33 * 2 + i) < 66 := by rw [UInt64.lt_iff_toNat_lt, e]; simp
    have h3 : UInt64.ofNat (33 * 2 + i) < 99 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    simp only [h1, h2, h3, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e]; simp
  · have h1 : ¬UInt64.ofNat (33 * 3 + i) < 33 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    have h2 : ¬UInt64.ofNat (33 * 3 + i) < 66 := by rw [UInt64.lt_iff_toNat_lt, e]; simp; omega
    have h3 : ¬UInt64.ofNat (33 * 3 + i) < 99 := by rw [UInt64.lt_iff_toNat_lt, e]; simp
    simp only [h1, h2, h3, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e]; simp

theorem liftCoeffs_unfold (p : Array Float) (N : UInt64) :
    liftCoeffs p N =
      if (paramsOk p && validN N) = true then
        if nodesOk (nodes p N) N = true then
          if ((channelResult p N 0).status == 0 && (channelResult p N 1).status == 0 &&
              (channelResult p N 2).status == 0 && (channelResult p N 3).status == 0) = true then
            ⟨0, concat4 (channelResult p N 0).relo (channelResult p N 1).relo
                (channelResult p N 2).relo (channelResult p N 3).relo,
              concat4 (channelResult p N 0).rehi (channelResult p N 1).rehi
                (channelResult p N 2).rehi (channelResult p N 3).rehi,
              concat4 (channelResult p N 0).imlo (channelResult p N 1).imlo
                (channelResult p N 2).imlo (channelResult p N 3).imlo,
              concat4 (channelResult p N 0).imhi (channelResult p N 1).imhi
                (channelResult p N 2).imhi (channelResult p N 3).imhi⟩
          else ⟨1, #[], #[], #[], #[]⟩
        else ⟨1, #[], #[], #[], #[]⟩
      else ⟨3, #[], #[], #[], #[]⟩ := rfl

theorem channels_ok (p : Array Float) (N : UInt64) :
    ((channelResult p N 0).status == 0 && (channelResult p N 1).status == 0 &&
      (channelResult p N 2).status == 0 && (channelResult p N 3).status == 0) = true ↔
      ∀ c < 4, (channelResult p N (UInt64.ofNat c)).status = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ c hc
    interval_cases c
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨⟨h 0 (by norm_num), h 1 (by norm_num)⟩, h 2 (by norm_num)⟩, h 3 (by norm_num)⟩

/-- **The calculation for invalid input**: status 3 with empty arrays. -/
theorem liftCoeffs_invalid {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64}
    (h : ¬ValidLift p N) : liftCoeffs p N = ⟨3, #[], #[], #[], #[]⟩ := by
  rw [liftCoeffs_unfold, ite_eq_right (fun hv => h ((liftOk_iff hp N).mp hv))]

/-- **A failed calculation**: on valid input, status 1 with empty arrays exactly when a node's
cell, lifted jets, or width bound, or a channel's estimate `M₂` or bridge result is not
accepted. -/
theorem liftCoeffs_failed {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64}
    (hv : ValidLift p N) (h : LiftFails p N) : liftCoeffs p N = ⟨1, #[], #[], #[], #[]⟩ := by
  rw [liftCoeffs_unfold, ite_eq_left ((liftOk_iff hp N).mpr hv)]
  by_cases hn : nodesOk (nodes p N) N = true
  · rw [ite_eq_left hn]
    rcases h with ⟨j, hj, hs⟩ | ⟨c, hc, hs⟩
    · exact absurd ((nodesOk_iff _ N).mp hn j hj) hs
    · rw [ite_eq_right fun hc' => hs ((channels_ok p N).mp hc' c hc)]
  · rw [ite_eq_right hn]

/-- **A successful calculation**: on valid input without a failed step, status 0 with the four
channels' bridge results in channel-major order. -/
theorem liftCoeffs_result {p : Array Float} (hp : p.size < 2 ^ 63) {N : UInt64}
    (hv : ValidLift p N) (h : ¬LiftFails p N) :
    liftCoeffs p N =
      ⟨0, concat4 (channelResult p N 0).relo (channelResult p N 1).relo
          (channelResult p N 2).relo (channelResult p N 3).relo,
        concat4 (channelResult p N 0).rehi (channelResult p N 1).rehi
          (channelResult p N 2).rehi (channelResult p N 3).rehi,
        concat4 (channelResult p N 0).imlo (channelResult p N 1).imlo
          (channelResult p N 2).imlo (channelResult p N 3).imlo,
        concat4 (channelResult p N 0).imhi (channelResult p N 1).imhi
          (channelResult p N 2).imhi (channelResult p N 3).imhi⟩ := by
  have hn : nodesOk (nodes p N) N = true :=
    (nodesOk_iff _ N).mpr fun j hj => by
      by_contra hs; exact h (Or.inl ⟨j, hj, hs⟩)
  have hc : ∀ c < 4, (channelResult p N (UInt64.ofNat c)).status = 0 := fun c hc => by
    by_contra hs; exact h (Or.inr ⟨c, hc, hs⟩)
  rw [liftCoeffs_unfold, ite_eq_left ((liftOk_iff hp N).mpr hv), ite_eq_left hn,
    ite_eq_left ((channels_ok p N).mpr hc)]

/-- **Status 1 means a failed calculation.** -/
theorem liftCoeffs_status_one {p : Array Float} (hp : p.size < 2 ^ 63) (N : UInt64) :
    (liftCoeffs p N).status = 1 ↔ ValidLift p N ∧ LiftFails p N := by
  by_cases hv : ValidLift p N
  · by_cases h : LiftFails p N
    · rw [liftCoeffs_failed hp hv h]; exact ⟨fun _ => ⟨hv, h⟩, fun _ => rfl⟩
    · rw [liftCoeffs_result hp hv h]
      exact ⟨fun e => by simp at e, fun ⟨_, h'⟩ => absurd h' h⟩
  · rw [liftCoeffs_invalid hp hv]
    exact ⟨fun e => absurd e (by decide), fun ⟨h', _⟩ => absurd h' hv⟩

/-- **The coefficients, exactly.**  `liftCoeffs` meets `LiftCoeffsCall` for parameter vectors of
fewer than `2^63` words: soundness, status 1 exactly for a failed step, and each channel from the
bridge on the program's own inputs. -/
theorem liftCoeffs_exact (p : Array Float) (N : UInt64) (hp : p.size < 2 ^ 63) :
    LiftCoeffsCall p N (liftCoeffs p N) := by
  by_cases hv : ValidLift p N
  swap
  · rw [liftCoeffs_invalid hp hv]
    refine ⟨⟨Or.inr (Or.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hv⟩,
      fun h => absurd h (by decide)⟩
  by_cases hf : LiftFails p N
  · rw [liftCoeffs_failed hp hv hf]
    refine ⟨⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by decide), fun h => absurd hv h⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨hv, hf⟩, fun _ => rfl⟩,
      fun h => absurd h (by decide)⟩
  rw [liftCoeffs_result hp hv hf]
  have hok : ∀ j < N.toNat, (nodes p N)[j]!.status = 0 := fun j hj => by
    by_contra hs; exact hf (Or.inl ⟨j, hj, hs⟩)
  have hc0 : ∀ c < 4, (channelResult p N (UInt64.ofNat c)).status = 0 := fun c hc => by
    by_contra hs; exact hf (Or.inr ⟨c, hc, hs⟩)
  have from_c := fun c hc => channel_from hp hv.2 hok c hc (hc0 c hc)
  have pick : ∀ c < 4, (if c = 0 then channelResult p N 0 else if c = 1 then channelResult p N 1
      else if c = 2 then channelResult p N 2 else channelResult p N 3) =
      channelResult p N (UInt64.ofNat c) := by
    intro c hc
    interval_cases c <;> rfl
  have get : ∀ c < 4, ∀ i < 33,
      (concat4 (channelResult p N 0).relo (channelResult p N 1).relo
          (channelResult p N 2).relo (channelResult p N 3).relo)[33 * c + i]! =
        (channelResult p N (UInt64.ofNat c)).relo[i]! ∧
      (concat4 (channelResult p N 0).rehi (channelResult p N 1).rehi
          (channelResult p N 2).rehi (channelResult p N 3).rehi)[33 * c + i]! =
        (channelResult p N (UInt64.ofNat c)).rehi[i]! ∧
      (concat4 (channelResult p N 0).imlo (channelResult p N 1).imlo
          (channelResult p N 2).imlo (channelResult p N 3).imlo)[33 * c + i]! =
        (channelResult p N (UInt64.ofNat c)).imlo[i]! ∧
      (concat4 (channelResult p N 0).imhi (channelResult p N 1).imhi
          (channelResult p N 2).imhi (channelResult p N 3).imhi)[33 * c + i]! =
        (channelResult p N (UInt64.ofNat c)).imhi[i]! := by
    intro c hc i hi
    rw [concat4_get _ _ _ _ c hc i hi, concat4_get _ _ _ _ c hc i hi, concat4_get _ _ _ _ c hc i hi,
      concat4_get _ _ _ _ c hc i hi, ← pick c hc]
    interval_cases c <;> simp
  refine ⟨⟨Or.inl rfl, ⟨fun h => by simp at h, fun h => absurd hv h⟩,
    fun h => absurd rfl h, fun _ => ⟨by simp [concat4, build_size], by simp [concat4, build_size],
      by simp [concat4, build_size], by simp [concat4, build_size], fun c hc i hi => ?_⟩⟩,
    ⟨fun h => by simp at h, fun ⟨_, h⟩ => absurd h hf⟩, fun _ c hc => ?_⟩
  · obtain ⟨-, -, hM, hS, hB⟩ := from_c c hc
    obtain ⟨g1, g2, g3, g4⟩ := get c hc i hi
    have hs := hB.1.2.2.2 (hc0 c hc)
    have hz := field_admissible p c (M := value (channelM2 p c).toBits) hM
    rw [← one_value.2] at hz
    have hcont := hs.2.2.2.2.2.2 _ hz hS i hi
    simp only [one_value.2, UInt64.reduceToNat, Nat.cast_ofNat] at hcont
    rw [g1, g2, g3, g4]
    exact hcont
  · refine channelFrom_holds hp hv.2 hok c hc (hc0 c hc) _ fun i hi => ?_
    dsimp only
    exact get c hc i hi

/-- A channel from the bridge on the program's own inputs comes from the bridge. -/
theorem ChannelFrom.bridge {p : Array Float} {N : UInt64} {r : Coefficients} {c : ℕ}
    (h : ChannelFrom p N r c) : ChannelBridge p N r c := by
  obtain ⟨hnode, -, hsz, hM, hS, -, hB, h0, hr⟩ := h
  exact ⟨channelSamples p N c, channelM2 p c, channelEta p N c, channelResult p N (UInt64.ofNat c),
    hsz, fun j hj => (hnode j hj).2.2.2.1, hM, hS, hB, h0, hr⟩

/-- **The coefficients.**  `liftCoeffs` meets the master relation `LiftCoeffsSpec`, which names no
definition of the program, for parameter vectors of fewer than `2^63` words. -/
theorem liftCoeffs_spec (p : Array Float) (N : UInt64) (hp : p.size < 2 ^ 63) :
    LiftCoeffsSpec p N (liftCoeffs p N) := by
  obtain ⟨hs, -, hc⟩ := liftCoeffs_exact p N hp
  exact ⟨hs, fun h0 c hcc => (hc h0 c hcc).bridge⟩

end Library.Numerics.Fourier.Lift
