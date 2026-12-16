module

public import Library.Numerics.Burgers.Series
public import Library.Numerics.Heat.Cells
public import Library.Numerics.Interval.FunctionsProof
public import Library.Numerics.Polynomial.IntervalProof

@[expose] public section

/-!
The enclosures of the Burgers checker's series.  `rowT` encloses the `q`-th derivative in `t` of a
row of coefficients, `phase` the shifted cosine and sine from enclosures of `cos θ` and `sin θ`,
`termI` one term of the series, and `seriesI` the series `serD` of every derivative order that the
checker uses, at every real point of the box.  The residual's intervals then enclose `r`, `r_x`,
and `r_t` (`residualI_encloses`, `residualXI_encloses`, `residualTI_encloses`).
-/

namespace Library.Numerics.Burgers

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds Library.Numerics.Heat LeanExe.Dialect Set

set_option exponentiation.threshold 4096

/-! ### Rows in `t` -/

/-- The word of a loop index below a count of words. -/
theorem ofNat_toNat {k : ℕ} {N : UInt64} (h : k < N.toNat) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (lt_trans h N.toNat_lt)

theorem dfac_toNat {j q : UInt64} (hq : q.toNat ≤ 2) (hj : j.toNat < 2 ^ 20) :
    (dfac j q).toNat = j.toNat.descFactorial q.toNat := by
  unfold dfac
  have hq' : q.toNat = 0 ∨ q.toNat = 1 ∨ q.toNat = 2 := by omega
  rcases hq' with h | h | h
  · have : q = 0 := UInt64.toNat_inj.mp (by simpa using h)
    subst this; simp
  · have : q = 1 := UInt64.toNat_inj.mp (by simpa using h)
    subst this; simp
  · have : q = 2 := UInt64.toNat_inj.mp (by simpa using h)
    subst this
    simp only [show ((2 : UInt64) == 0) = false by decide, show ((2 : UInt64) == 1) = false by decide,
      Bool.false_eq_true, ite_false]
    rcases Nat.eq_zero_or_pos j.toNat with hz | hz
    · have : j = 0 := UInt64.toNat_inj.mp (by simpa using hz)
      subst this; decide
    · have hj1 : (j - 1).toNat = j.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
      rw [UInt64.toNat_mul, hj1, Nat.mod_eq_of_lt (by
        have := Nat.mul_le_mul (show j.toNat ≤ 2 ^ 20 by omega) (show j.toNat - 1 ≤ 2 ^ 20 by omega)
        omega)]
      rw [show (2 : UInt64).toNat = 2 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
      ring

theorem tcoef_encloses (n : UInt64) (c : Array Float) (row q i : UInt64) (hn : n.toNat ≤ 2 ^ 12)
    (hrow : row.toNat < 2 ^ 13) (hq : q.toNat ≤ 2) (hi : i.toNat < 2 ^ 12) :
    Encloses (tcoef n c row q i)
      (cv c (row.toNat * n.toNat + (i.toNat + q.toNat)) *
        ((i.toNat + q.toNat).descFactorial q.toNat : ℝ)) := by
  have hiq : (i + q).toNat = i.toNat + q.toNat := by
    rw [UInt64.toNat_add]; omega
  have hmul : row.toNat * n.toNat ≤ 2 ^ 13 * 2 ^ 12 := Nat.mul_le_mul hrow.le hn
  have h1 : (row * n).toNat = row.toNat * n.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (row * n + i).toNat = row.toNat * n.toNat + i.toNat := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  have hidx : (row * n + i + q).toNat = row.toNat * n.toNat + (i.toNat + q.toNat) := by
    rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]; omega
  have hd := dfac_toNat (j := i + q) hq (by rw [hiq]; omega)
  have hdle : (dfac (i + q) q).toNat ≤ 2 ^ 53 := by
    rw [hd, hiq]
    calc (i.toNat + q.toNat).descFactorial q.toNat ≤ (i.toNat + q.toNat) ^ q.toNat :=
          Nat.descFactorial_le_pow _ _
      _ ≤ (2 ^ 13) ^ q.toNat := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ 13) ^ 2 := Nat.pow_le_pow_right (by norm_num) hq
      _ ≤ 2 ^ 53 := by norm_num
  have e := encloses_mul (encloses_point c[(row * n + i + q).toNat]!) (encloses_nat hdle)
  rw [hidx, hd, hiq] at e
  unfold tcoef cv
  rw [hidx]
  exact e

/-- `Σ_{i<n-q} a(i + q) (i + q)↓q tⁱ = Σ_{j<n} a j tfac q j t`. -/
theorem sum_shift_tfac (a : ℕ → ℝ) (n q : ℕ) (hq : q ≤ n) (t : ℝ) :
    ∑ i ∈ Finset.range (n - q), a (i + q) * ((i + q).descFactorial q : ℝ) * t ^ i =
      ∑ j ∈ Finset.range n, a j * tfac q j t := by
  rw [← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_Ico_eq_sum_range]
  have h0 : ∑ j ∈ Finset.range q, a j * tfac q j t = 0 :=
    Finset.sum_eq_zero fun j hj => by
      unfold tfac
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj)]
      simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tfac
  rw [show q + i - q = i by omega, show q + i = i + q by omega]
  ring

theorem rowT_encloses (n : UInt64) (c : Array Float) (row q : UInt64) (hn : n.toNat ≤ 2 ^ 12)
    (hrow : row.toNat < 2 ^ 13) (hq : q.toNat ≤ 2) {T : Interval} {t : ℝ} (hT : Encloses T t) :
    Encloses (rowT n c row q T)
      (∑ j ∈ Finset.range n.toNat, cv c (row.toNat * n.toNat + j) * tfac q.toNat j t) := by
  unfold rowT
  by_cases hqn : q < n
  · rw [ite_eq_left (by simpa using hqn)]
    have hqn' : q.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hqn
    have hN : (n - q).toNat = n.toNat - q.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hqn'.le)]
    have h := horner_loop_encloses (N := n - q) (by rw [hN]; omega) (tcoef n c row q)
      (fun i => cv c (row.toNat * n.toNat + (i + q.toNat)) * ((i + q.toNat).descFactorial q.toNat : ℝ))
      hT fun i hi => tcoef_encloses n c row q i hn hrow hq (by rw [hN] at hi; omega)
    rw [hN, sum_shift_tfac (fun j => cv c (row.toNat * n.toNat + j)) _ _ hqn'.le] at h
    exact h
  · rw [ite_eq_right (by simpa using hqn)]
    have hqn' : n.toNat ≤ q.toNat := by
      have := UInt64.lt_iff_toNat_lt.not.mp hqn; omega
    have : ∑ j ∈ Finset.range n.toNat, cv c (row.toNat * n.toNat + j) * tfac q.toNat j t = 0 :=
      Finset.sum_eq_zero fun j hj => by
        unfold tfac
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hj; omega)]
        simp
    rw [this]
    exact encloses_zero

/-! ### Phases and powers -/

theorem cosD_cases (θ : ℝ) :
    cosD 0 θ = Real.cos θ ∧ cosD 1 θ = -Real.sin θ ∧ cosD 2 θ = -Real.cos θ ∧
      cosD 3 θ = Real.sin θ := by
  unfold cosD
  refine ⟨by simp, by simp [Real.cos_add_pi_div_two], ?_, ?_⟩
  · rw [show θ + ((2 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi by push_cast; ring, Real.cos_add_pi]
  · rw [show θ + ((3 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi]
    ring

theorem sinD_cases (θ : ℝ) :
    sinD 0 θ = Real.sin θ ∧ sinD 1 θ = Real.cos θ ∧ sinD 2 θ = -Real.sin θ ∧
      sinD 3 θ = -Real.cos θ := by
  unfold sinD
  refine ⟨by simp, by simp [Real.sin_add_pi_div_two], ?_, ?_⟩
  · rw [show θ + ((2 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi by push_cast; ring, Real.sin_add_pi]
  · rw [show θ + ((3 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi + Real.pi / 2 by push_cast; ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi]

theorem phase_encloses {C S : Interval} {θ : ℝ} (hC : Encloses C (Real.cos θ))
    (hS : Encloses S (Real.sin θ)) {p : UInt64} (hp : p.toNat < 4) :
    Encloses (phase C S p false) (cosD p.toNat θ) ∧ Encloses (phase C S p true) (sinD p.toNat θ) := by
  obtain ⟨c0, c1, c2, c3⟩ := cosD_cases θ
  obtain ⟨s0, s1, s2, s3⟩ := sinD_cases θ
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
    have : p.toNat = 0 ∨ p.toNat = 1 ∨ p.toNat = 2 ∨ p.toNat = 3 := by omega
    rcases this with h | h | h | h
    · exact Or.inl (UInt64.toNat_inj.mp (by simpa using h))
    · exact Or.inr (Or.inl (UInt64.toNat_inj.mp (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp (by simpa using h))))
  rcases hp' with rfl | rfl | rfl | rfl
  · simp only [phase]; rw [show (0 : UInt64).toNat = 0 from rfl, c0, s0]
    exact ⟨by simpa using hC, by simpa using hS⟩
  · simp only [phase]; rw [show (1 : UInt64).toNat = 1 from rfl, c1, s1]
    exact ⟨by simpa using encloses_neg hS, by simpa using hC⟩
  · simp only [phase]; rw [show (2 : UInt64).toNat = 2 from rfl, c2, s2]
    exact ⟨by simpa using encloses_neg hC, by simpa using encloses_neg hS⟩
  · simp only [phase]; rw [show (3 : UInt64).toNat = 3 from rfl, c3, s3]
    exact ⟨by simpa using hS, by simpa using encloses_neg hC⟩

theorem encloses_one : Encloses (point 1.0) 1 := by
  have h := Heat.encloses_point 1.0
  rwa [one_value.2] at h

theorem ipow_encloses {A : Interval} {a : ℝ} (hA : Encloses A a) (p : UInt64) :
    Encloses (ipow A p) (a ^ p.toNat) := by
  unfold ipow
  refine loop_induction (P := fun k s => Encloses s (a ^ k)) (by simpa using encloses_one) ?_
  intro k s _ hs
  rw [pow_succ]
  exact encloses_mul hs hA

/-! ### The series -/

theorem two_value : value (2.0 : Float).toBits = 2 := by
  have hb : (2.0 : Float).toBits = 0x4000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 1075 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

/-- The interval of `ω = 2π/L`. -/
theorem encloses_omega (len : Float) :
    Encloses (div (mul (point 2.0) piI) (point len)) (omega (value len.toBits)) := by
  have h := encloses_div (encloses_mul (Heat.encloses_point 2.0) encloses_pi)
    (Heat.encloses_point len)
  rw [two_value] at h
  exact h

/-- The facts on the sizes that the series need. -/
structure Sizes (K n : UInt64) : Prop where
  K1 : 1 ≤ K.toNat
  K2 : K.toNat ≤ 2 ^ 12
  n1 : 1 ≤ n.toNat
  n2 : n.toNat ≤ 2 ^ 12

theorem termI_encloses (n : UInt64) (c : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) {p q k : UInt64}
    (hp : p.toNat < 4) (hq : q.toNat ≤ 2) (hk : k.toNat < 2 ^ 12) (hn : n.toNat ≤ 2 ^ 12) :
    Encloses (termI Float64.Trig.invPi Float64.Trig.halfPi n c W X T p q k)
      (((k.toNat : ℝ) * ω) ^ p.toNat * ∑ j ∈ Finset.range n.toNat,
        (cv c (2 * k.toNat * n.toNat + j) * cosD p.toNat (k.toNat * ω * x) +
          cv c ((2 * k.toNat + 1) * n.toNat + j) * sinD p.toNat (k.toNat * ω * x)) *
          tfac q.toNat j t) := by
  have h2k : (2 * k).toNat = 2 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have h2k1 : (2 * k + 1).toNat = 2 * k.toNat + 1 := by
    rw [UInt64.toNat_add, h2k]; simp; omega
  have hkw := encloses_mul (encloses_nat (k := k) (by omega)) hW
  have hth := encloses_mul hkw hX
  obtain ⟨pc, ps⟩ := phase_encloses (encloses_cosI hth) (encloses_sinI hth) hp
  have ra := rowT_encloses n c (2 * k) q hn (by rw [h2k]; omega) hq hT
  have rb := rowT_encloses n c (2 * k + 1) q hn (by rw [h2k1]; omega) hq hT
  rw [h2k] at ra
  rw [h2k1] at rb
  have e := encloses_mul (ipow_encloses hkw p) (encloses_add (encloses_mul ra pc) (encloses_mul rb ps))
  unfold termI
  convert e using 1
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem seriesI_encloses (K n : UInt64) (c : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) {p q : UInt64}
    (hp : p.toNat < 4) (hq : q.toNat ≤ 2) (hs : Sizes K n) :
    Encloses (seriesI Float64.Trig.invPi Float64.Trig.halfPi K n c W X T p q)
      (serD K.toNat n.toNat ω c p.toNat q.toNat x t) := by
  unfold seriesI serD
  refine loop_induction (P := fun m s => Encloses s (∑ k ∈ Finset.range m, ((k : ℝ) * ω) ^ p.toNat *
    ∑ j ∈ Finset.range n.toNat, (cv c (2 * k * n.toNat + j) * cosD p.toNat (k * ω * x) +
      cv c ((2 * k + 1) * n.toNat + j) * sinD p.toNat (k * ω * x)) * tfac q.toNat j t))
    (by simpa using encloses_zero) ?_
  intro m s hm hs'
  rw [Finset.sum_range_succ]
  have hk : (UInt64.ofNat m).toNat = m := ofNat_toNat hm
  have := termI_encloses n c hW hX hT (k := UInt64.ofNat m) hp hq (by rw [hk]; have := hs.K2; omega) hs.n2
  rw [hk] at this
  exact encloses_add hs' this

/-! ### The residual and its derivatives -/

/-- The residual `v_t + v v_x - ν v_xx - f` through the series. -/
noncomputable def rser (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 0 1 x t + serD K n ω v 0 0 x t * serD K n ω v 1 0 x t - ν * serD K n ω v 2 0 x t -
    serD K n ω f 0 0 x t

/-- `r_x = v_tx + v_x² + v v_xx - ν v_xxx - f_x`. -/
noncomputable def rxser (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 1 1 x t + serD K n ω v 1 0 x t * serD K n ω v 1 0 x t +
    serD K n ω v 0 0 x t * serD K n ω v 2 0 x t - ν * serD K n ω v 3 0 x t - serD K n ω f 1 0 x t

/-- `r_t = v_tt + v_t v_x + v v_tx - ν v_txx - f_t`. -/
noncomputable def rtser (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 0 2 x t + serD K n ω v 0 1 x t * serD K n ω v 1 0 x t +
    serD K n ω v 0 0 x t * serD K n ω v 1 1 x t - ν * serD K n ω v 2 1 x t - serD K n ω f 0 1 x t

theorem hasDerivAt_rser_x (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    HasDerivAt (fun y => rser ν ω K n v f y t) (rxser ν ω K n v f x t) x := by
  unfold rser rxser
  have h := ((((hasDerivAt_serD_x K n ω v 0 1 x t).add ((hasDerivAt_serD_x K n ω v 0 0 x t).mul
    (hasDerivAt_serD_x K n ω v 1 0 x t))).sub ((hasDerivAt_serD_x K n ω v 2 0 x t).const_mul ν)).sub
    (hasDerivAt_serD_x K n ω f 0 0 x t))
  exact h.congr_deriv (by ring)

theorem hasDerivAt_rser_t (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    HasDerivAt (fun s => rser ν ω K n v f x s) (rtser ν ω K n v f x t) t := by
  unfold rser rtser
  have h := ((((hasDerivAt_serD_t K n ω v 0 1 x t).add ((hasDerivAt_serD_t K n ω v 0 0 x t).mul
    (hasDerivAt_serD_t K n ω v 1 0 x t))).sub ((hasDerivAt_serD_t K n ω v 2 0 x t).const_mul ν)).sub
    (hasDerivAt_serD_t K n ω f 0 0 x t))
  refine h.congr_deriv ?_
  have e1 : serD K n ω v (1) (0 + 1) x t = serD K n ω v 1 1 x t := rfl
  ring

/-- The residual of the specification is the series' residual. -/
theorem residual_eq (ν L : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    residual ν L K n v f x t = rser ν (omega L) K n v f x t := by
  have hv : (fun s => tpoly K n L v x s) = fun s => serD K n (omega L) v 0 0 x s :=
    funext fun s => (serD_zero K n L v x s).symm
  have hvx : ∀ s, (fun y => tpoly K n L v y s) = fun y => serD K n (omega L) v 0 0 y s :=
    fun s => funext fun y => (serD_zero K n L v y s).symm
  have hd1 : (fun y => deriv (fun z => tpoly K n L v z t) y) =
      fun y => serD K n (omega L) v 1 0 y t := by
    funext y
    rw [hvx]
    exact (hasDerivAt_serD_x K n _ v 0 0 y t).deriv
  have a1 : deriv (fun s => tpoly K n L v x s) t = serD K n (omega L) v 0 1 x t := by
    rw [hv]; exact (hasDerivAt_serD_t K n _ v 0 0 x t).deriv
  have a2 : deriv (fun y => tpoly K n L v y t) x = serD K n (omega L) v 1 0 x t := by
    rw [hvx]; exact (hasDerivAt_serD_x K n _ v 0 0 x t).deriv
  have a3 : deriv (fun y => deriv (fun z => tpoly K n L v z t) y) x =
      serD K n (omega L) v 2 0 x t := by
    rw [hd1]; exact (hasDerivAt_serD_x K n _ v 1 0 x t).deriv
  unfold residual rser
  rw [a1, a2, a3, ← serD_zero K n L f x t, ← serD_zero K n L v x t]

theorem encloses_nu (nu : Float) : Encloses (point nu) (value nu.toBits) := Heat.encloses_point nu

theorem residualI_encloses (nu : Float) (K n : UInt64) (v f : Array Float) {W X T : Interval}
    {ω x t : ℝ} (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualI Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T)
      (rser (value nu.toBits) ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  unfold residualI rser
  exact encloses_sub (encloses_sub (encloses_add (s v 0 1 (by decide) (by decide))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (encloses_mul (encloses_nu nu) (s v 2 0 (by decide) (by decide))))
    (s f 0 0 (by decide) (by decide))

theorem residualXI_encloses (nu : Float) (K n : UInt64) (v f : Array Float) {W X T : Interval}
    {ω x t : ℝ} (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualXI Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T
      (seriesI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T 1 0))
      (rxser (value nu.toBits) ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  unfold residualXI rxser
  exact encloses_sub (encloses_sub (encloses_add (encloses_add (s v 1 1 (by decide) (by decide))
    (encloses_mul (s v 1 0 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 2 0 (by decide) (by decide))))
    (encloses_mul (encloses_nu nu) (s v 3 0 (by decide) (by decide))))
    (s f 1 0 (by decide) (by decide))

theorem residualTI_encloses (nu : Float) (K n : UInt64) (v f : Array Float) {W X T : Interval}
    {ω x t : ℝ} (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualTI Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T
      (seriesI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T 1 0))
      (rtser (value nu.toBits) ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  unfold residualTI rtser
  exact encloses_sub (encloses_sub (encloses_add (encloses_add (s v 0 2 (by decide) (by decide))
    (encloses_mul (s v 0 1 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 1 1 (by decide) (by decide))))
    (encloses_mul (encloses_nu nu) (s v 2 1 (by decide) (by decide))))
    (s f 0 1 (by decide) (by decide))

theorem slopeI_encloses (K n : UInt64) (v : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T)
      (-serD K.toNat n.toNat ω v 1 0 x t * (1 / 2)) := by
  have hh : value (0.5 : Float).toBits = 1 / 2 := by
    have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
    have hsv : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
    simp only [hb, value, hsv]; push_cast; norm_num
  have e := encloses_mul (encloses_neg (seriesI_encloses K n v hW hX hT (p := 1) (q := 0)
    (by decide) (by decide) hs)) (Heat.encloses_point 0.5)
  rw [hh] at e
  exact e

end Library.Numerics.Burgers
