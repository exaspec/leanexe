module

public import Library.Numerics.Fourier.Fno.Spec
public import Library.Numerics.Fourier.Layer.Input

@[expose] public section

/-!
The jets of one cell.  `affineCell_sound` reads the jet family's `jetAffine` on one row of `W` as
the jet of `Σ_j W_cj z_j + b_c`, passing the channels' jets on the cell to `jetAffine_sound` through
`jetBox_of_coords` and back through `jetOn_coord`.  `spectralCell_sound` sums the spectral sum's
real jets of the channels by induction over the loop, with `jetAdd_sound` at each step, and
`coeffField_sound` places each channel's coefficients in the intervals of `coeffField` by the
coefficient family's `fourierCoeff_sound`.  Each accepted jet is valid (`affineCell_valid`,
`jetAdd_valid`).
-/

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat vec)
open Library.Numerics.LinearAlgebra.Interval.Affine (mat)
open Library.Numerics.Integration (node CellBounds ValidNodes)
open Library.Numerics.Integration.Fourier (coeff fourierCoeff fourierCoeffWith)
open Library.Numerics.Fourier.Layer (cellAt jetOn_point jetValid_of_jetOn jetTanh_valid
  cellAt_of_accepted spectralSum_congr)
open MeasureTheory

/-! ### Words -/

theorem w_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat :=
  by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem w_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat :=
  by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_of_eq {w : UInt64} {N : ℕ} (h : w = UInt64.ofNat N) (hN : N < 2 ^ 64) :
    w.toNat = N := by rw [h, ofNat_toNat hN]

theorem toNat_mul_add {a b c : UInt64} (h : a.toNat * b.toNat + c.toNat < 2 ^ 64) :
    (a * b + c).toNat = a.toNat * b.toNat + c.toNat := by
  have h1 : a.toNat * b.toNat < 2 ^ 64 := by omega
  rw [w_add (by rw [w_mul h1]; exact h), w_mul h1]

theorem toNat_add_mul_add {a b c d : UInt64} (h : a.toNat + b.toNat * c.toNat + d.toNat < 2 ^ 64) :
    (a + b * c + d).toNat = a.toNat + b.toNat * c.toNat + d.toNat := by
  have h1 : b.toNat * c.toNat < 2 ^ 64 := by omega
  have h2 : (a + b * c).toNat = a.toNat + b.toNat * c.toNat := by
    rw [w_add (by rw [w_mul h1]; omega), w_mul h1]
  rw [w_add (by rw [h2]; exact h), h2]

/-! ### Valid jets -/

/-- An accepted sum of two jets is valid: the sum of the quadratics that the operands enclose on a
point cell is enclosed by the result there. -/
theorem jetAdd_valid {A B : Jet2} (h : Accepted (jetAdd A B)) : JetValid (jetAdd A B) := by
  obtain ⟨-, -, hT, -⟩ := jetAdd_sound A B
  obtain ⟨hA, hB, hon, -⟩ := hT h
  exact jetValid_of_jetOn le_rfl (hon 0 0 _ _ (jetOn_point hA 0) (jetOn_point hB 0))

theorem accepted_of_valid {J : Jet2} (h : JetValid J) : Accepted J := ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-! ### The affine map of one row -/

/-- The jet of the zero-th coordinate of a vector of jets is its coordinate jet. -/
theorem jetAt_zero (vlo vhi d1lo d1hi d2lo d2hi : Array Float) :
    jetAt vlo vhi d1lo d1hi d2lo d2hi 0 = coordJet vlo vhi d1lo d1hi d2lo d2hi 0 := rfl

/-- On a cell on which channel `j` of the field has a jet enclosing `z j` for every `j < cin`, an
accepted `affineCell` encloses `Σ_j W_cj z_j + b_c`. -/
theorem affineCell_sound {P vlo vhi d1lo d1hi d2lo d2hi : Array Float} {off cin cout n c i : UInt64}
    (hcin : cin.toNat ≤ 256) (hcout : cout.toNat ≤ 256) (hn : n.toNat ≤ 2 ^ 20)
    (hc : c.toNat < cout.toNat) (hi : i.toNat < n.toNat) (hoff : off.toNat ≤ 2 ^ 40)
    (hacc : Accepted (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i))
    {z : ℕ → ℝ → ℝ} {a b : ℝ}
    (hz : ∀ j < cin.toNat,
      JetOn (cellAt vlo vhi d1lo d1hi d2lo d2hi (j * n.toNat + i.toNat)) a b (z j)) :
    JetOn (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i) a b
      (affineMap P off.toNat cin.toNat cout.toNat z c.toNat) := by
  have hb1 : ∀ v : Float, (LeanExe.build (1 : UInt64) fun _ => v).size = 1 := fun v => by
    rw [LeanExe.Dialect.build_size]; rfl
  have hbc : ∀ f : UInt64 → Float, (LeanExe.build cin f).size = cin.toNat := fun f => by
    rw [LeanExe.Dialect.build_size]
  have hg : ∀ (f : UInt64 → Float) (j : ℕ), j < cin.toNat →
      (LeanExe.build cin f)[j]! = f (UInt64.ofNat j) := fun f j hj =>
    LeanExe.Dialect.build_get hj
  have hidx : ∀ j < cin.toNat, (UInt64.ofNat j * n + i).toNat = j * n.toNat + i.toNat :=
    fun j hj => by
      have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
      have m1 : j * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn
      rw [toNat_mul_add (by rw [hj']; omega), hj']
  have hwidx : ∀ j < cin.toNat, (off + c * cin + UInt64.ofNat j).toNat =
      off.toNat + c.toNat * cin.toNat + j := fun j hj => by
    have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have m1 : c.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul (by omega) hcin
    rw [toNat_add_mul_add (by rw [hj']; omega), hj']
  have hbidx : (off + cout * cin + c).toNat = off.toNat + cout.toNat * cin.toNat + c.toNat := by
    have m1 : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin
    rw [toNat_add_mul_add (by omega)]
  set Wr := LeanExe.build cin fun j => P[(off + c * cin + j).toNat]! with hWr
  set br := LeanExe.build (1 : UInt64) fun _ => P[(off + cout * cin + c).toNat]! with hbr
  set V := fun (A : Array Float) => LeanExe.build cin fun j => A[(j * n + i).toNat]! with hV
  set Aff := jetAffine Wr br (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) 1 cin with hAff
  have hloc : affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i =
      if Aff.status == 0 then jetAt Aff.vlo Aff.vhi Aff.d1lo Aff.d1hi Aff.d2lo Aff.d2hi 0
      else rejectedJet := rfl
  by_cases hs : Aff.status = 0
  swap
  · rw [hloc, ite_eq_right (by simpa using hs)] at hacc
    exact absurd hacc.1 (by decide)
  rw [hloc, ite_eq_left (by simpa using hs)]
  have spec := jetAffine_sound (m := 1) (n := cin) (W := Wr) (b := br) (vlo := V vlo)
    (vhi := V vhi) (d1lo := V d1lo) (d1hi := V d1hi) (d2lo := V d2lo) (d2hi := V d2hi)
    (by rw [hbc]; omega) (by rw [hb1]; norm_num) (by rw [hbc]; omega) (by rw [hbc]; omega)
    (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega)
  rw [← hAff, show (1 : UInt64).toNat = 1 from rfl] at spec
  obtain ⟨-, -, h0, -⟩ := spec
  obtain ⟨-, hfin, hbox, -⟩ := h0 hs
  have hin : JetBox cin.toNat (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) a b
      (fun t j => z j t) := by
    refine jetBox_of_coords (z := fun j => z j) fun j => ?_
    have e : coordJet (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) j =
        cellAt vlo vhi d1lo d1hi d2lo d2hi (j.val * n.toNat + i.toNat) := by
      unfold coordJet cellAt
      simp only [hV]
      rw [hg _ _ j.isLt, hg _ _ j.isLt, hg _ _ j.isLt, hg _ _ j.isLt, hg _ _ j.isLt,
        hg _ _ j.isLt, hidx _ j.isLt]
    rw [e]
    exact hz j j.isLt
  have hout := jetOn_coord (hbox a b _ hin) ⟨0, by norm_num⟩ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hfin ⊢
    exact ⟨(hfin.1.2 0 (by norm_num)), (hfin.2.1.2 0 (by norm_num)),
      (hfin.2.2.1.2 0 (by norm_num)), (hfin.2.2.2.1.2 0 (by norm_num)),
      (hfin.2.2.2.2.1.2 0 (by norm_num)), (hfin.2.2.2.2.2.2 0 (by norm_num))⟩)
  rw [jetAt_zero]
  convert hout using 1
  funext t
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mat, vec, zero_mul, zero_add]
  unfold affineMap par
  rw [← Fin.sum_univ_eq_sum_range (fun j => value P[off.toNat + c.toNat * cin.toNat + j]!.toBits *
    z j t) cin.toNat]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hWr, hg _ _ j.isLt, hwidx _ j.isLt]
  · rw [hbr, LeanExe.Dialect.build_get (by norm_num), hbidx]

/-- An accepted `affineCell` is valid. -/
theorem affineCell_valid {P vlo vhi d1lo d1hi d2lo d2hi : Array Float} {off cin cout n c i : UInt64}
    (hcin : cin.toNat ≤ 256)
    (hacc : Accepted (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i)) :
    JetValid (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i) := by
  have hb1 : ∀ v : Float, (LeanExe.build (1 : UInt64) fun _ => v).size = 1 := fun v => by
    rw [LeanExe.Dialect.build_size]; rfl
  have hbc : ∀ f : UInt64 → Float, (LeanExe.build cin f).size = cin.toNat := fun f => by
    rw [LeanExe.Dialect.build_size]
  set Wr := LeanExe.build cin fun j => P[(off + c * cin + j).toNat]! with hWr
  set br := LeanExe.build (1 : UInt64) fun _ => P[(off + cout * cin + c).toNat]! with hbr
  set V := fun (A : Array Float) => LeanExe.build cin fun j => A[(j * n + i).toNat]! with hV
  set Aff := jetAffine Wr br (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) 1 cin with hAff
  have hloc : affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i =
      if Aff.status == 0 then jetAt Aff.vlo Aff.vhi Aff.d1lo Aff.d1hi Aff.d2lo Aff.d2hi 0
      else rejectedJet := rfl
  by_cases hs : Aff.status = 0
  swap
  · rw [hloc, ite_eq_right (by simpa using hs)] at hacc
    exact absurd hacc.1 (by decide)
  rw [hloc, ite_eq_left (by simpa using hs)]
  have spec := jetAffine_sound (m := 1) (n := cin) (W := Wr) (b := br) (vlo := V vlo)
    (vhi := V vhi) (d1lo := V d1lo) (d1hi := V d1hi) (d2lo := V d2lo) (d2hi := V d2hi)
    (by rw [hbc]; omega) (by rw [hb1]; norm_num) (by rw [hbc]; omega) (by rw [hbc]; omega)
    (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega)
  rw [← hAff, show (1 : UInt64).toNat = 1 from rfl] at spec
  obtain ⟨-, -, h0, -⟩ := spec
  obtain ⟨-, hfin, -, -⟩ := h0 hs
  have hord := jetAffine_ordered (m := 1) (n := cin) (W := Wr) (b := br) (vlo := V vlo)
    (vhi := V vhi) (d1lo := V d1lo) (d1hi := V d1hi) (d2lo := V d2lo) (d2hi := V d2hi)
    (by rw [hbc]; omega) (by rw [hb1]; norm_num) (by rw [hbc]; omega) (by rw [hbc]; omega)
    (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega) hs 0
    (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hfin
  exact ⟨⟨rfl, hfin.1.2 0 (by norm_num), hfin.2.1.2 0 (by norm_num), hord.1⟩,
    ⟨rfl, hfin.2.2.1.2 0 (by norm_num), hfin.2.2.2.1.2 0 (by norm_num), hord.2.1⟩,
    ⟨rfl, hfin.2.2.2.2.1.2 0 (by norm_num), hfin.2.2.2.2.2.2 0 (by norm_num), hord.2.2⟩⟩

/-! ### The coefficients of the channels -/

open Library.Numerics.Integration.Fourier (count_toNat mode_toInt fourierCoeff_sound) in
/-- The intervals of `coeffField` contain the coefficients of every function that is integrable on
`[0, L]` and lies in channel `j`'s value intervals on the cells, in the layout of the spectral sum's
`CoeffIn`. -/
theorem coeffField_sound {xs vlo vhi : Array Float} {L : Float} {n cin K : UInt64}
    (hxs : xs.size < 2 ^ 64) (hcin : cin.toNat ≤ 256) (hK : K.toNat ≤ 1024)
    (hn : n.toNat ≤ 2 ^ 20)
    (hs : (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L
      vlo vhi n cin K).status = 0) (j : ℕ) (hj : j < cin.toNat) (z : ℝ → ℝ)
    (hz : IntervalIntegrable z volume 0 (value L.toBits))
    (hcb : CellBounds z xs (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!)) :
    CoeffIn
      (LeanExe.build (2 * K + 1) fun k => (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).relo[(UInt64.ofNat j *
          (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).rehi[(UInt64.ofNat j *
          (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).imlo[(UInt64.ofNat j *
          (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).imhi[(UInt64.ofNat j *
          (2 * K + 1) + k).toNat]!)
      K.toNat (coeff z (value L.toBits)) := by
  have hm : (2 * K + 1).toNat = 2 * K.toNat + 1 := count_toNat (by omega)
  have hcmb : cin.toNat * (2 * K.toNat + 1) ≤ 256 * 2049 := Nat.mul_le_mul hcin (by omega)
  have hcm : (cin * (2 * K + 1)).toNat = cin.toNat * (2 * K.toNat + 1) := by
    rw [w_mul (by rw [hm]; omega), hm]
  set m := 2 * K + 1 with hmdef
  set cs := LeanExe.build (cin * m) fun t =>
    fourierCoeffWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
      (LeanExe.build n fun i => vlo[((t / m) * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[((t / m) * n + i).toNat]!) L
      ((t % m).toInt64 - K.toInt64) with hcs
  have hcf : coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      xs L vlo vhi n cin K =
      if LeanExe.loop (cin * m) true fun t ok =>
          ok && (cs[t.toNat]!.1.status == 0 && cs[t.toNat]!.2.status == 0) then
        ⟨0, LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.lo,
          LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.hi,
          LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.lo,
          LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.hi⟩
      else ⟨1, #[], #[], #[], #[]⟩ := rfl
  by_cases hl : (LeanExe.loop (cin * m) true fun t ok =>
      ok && (cs[t.toNat]!.1.status == 0 && cs[t.toNat]!.2.status == 0)) = true
  swap
  · rw [hcf, ite_eq_right hl] at hs; exact absurd hs (by decide)
  have hall := LeanExe.Dialect.loop_and_iff.mp hl
  rw [hcf, ite_eq_left hl]
  intro k hk
  rw [Finset.mem_Icc] at hk
  set q := (k + K.toNat).toNat with hqdef
  have hq : q < m.toNat := by rw [hm]; omega
  have hqk : (q : ℤ) - K.toNat = k := by omega
  have ht : j * (2 * K.toNat + 1) + q < (cin * m).toNat := by
    rw [hcm]
    have : j * (2 * K.toNat + 1) + (2 * K.toNat + 1) ≤ cin.toNat * (2 * K.toNat + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    rw [hm] at hq; omega
  have hjq : (UInt64.ofNat j * m + UInt64.ofNat q).toNat = j * (2 * K.toNat + 1) + q := by
    have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have hq' : (UInt64.ofNat q).toNat = q := ofNat_toNat (by omega)
    have : j * (2 * K.toNat + 1) ≤ 256 * 2049 := Nat.mul_le_mul (by omega) (by omega)
    rw [toNat_mul_add (by rw [hj', hq', hm]; omega), hj', hq', hm]
  have hdiv : UInt64.ofNat (j * (2 * K.toNat + 1) + q) / m = UInt64.ofNat j := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, ofNat_toNat (by omega), ofNat_toNat (by omega), hm]
    rw [hm] at hq
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : UInt64.ofNat (j * (2 * K.toNat + 1) + q) % m = UInt64.ofNat q := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, ofNat_toNat (by omega), ofNat_toNat (by omega), hm]
    rw [hm] at hq
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hc := hall _ ht
  rw [ofNat_toNat (by omega)] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hget : ∀ f : (Interval × Interval) → Float,
      (LeanExe.build m fun k => (LeanExe.build (cin * m) fun t => f cs[t.toNat]!)[(UInt64.ofNat j *
        m + k).toNat]!)[q]! = f cs[j * (2 * K.toNat + 1) + q]! := fun f => by
    rw [LeanExe.Dialect.build_get hq, hjq, LeanExe.Dialect.build_get ht, ofNat_toNat (by omega)]
  have hcs : cs[j * (2 * K.toNat + 1) + q]! = fourierCoeff xs
      (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!) L
      ((UInt64.ofNat q).toInt64 - K.toInt64) := by
    rw [hcs, LeanExe.Dialect.build_get ht, hdiv, hmod]
    rfl
  obtain ⟨e, he⟩ := mode_toInt (K := K) (by omega) (j := q) (by rw [hm] at hq; exact hq)
  have hsz : ∀ A : Array Float, (LeanExe.build n fun i => A[(UInt64.ofNat j * n + i).toNat]!).size
      < 2 ^ 64 := fun A => by rw [LeanExe.Dialect.build_size]; omega
  have hsound := fourierCoeff_sound (k := (UInt64.ofNat q).toInt64 - K.toInt64) hxs (hsz vlo)
    (hsz vhi) (by rw [← hcs]; exact hc.1)
  obtain ⟨c1, c2⟩ := hsound.2.2.2 z hz hcb
  rw [e, hqk, ← hcs] at c1 c2
  rw [hget (fun p => p.1.lo), hget (fun p => p.1.hi), hget (fun p => p.2.lo),
    hget (fun p => p.2.hi)]
  exact ⟨c1.2.2.2.1, c1.2.2.2.2, c2.2.2.2.1, c2.2.2.2.2⟩

/-! ### The spectral term of one cell -/

theorem spectralJetWith_eq (L a b : Float) (rre rim zrl zrh zil zih : Array Float) :
    spectralJetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L a b
      rre rim zrl zrh zil zih = spectralJet L a b rre rim zrl zrh zil zih := rfl

theorem zero_contains : Contains (⟨0, 0.0, 0.0⟩ : Interval) 0 := by
  refine ⟨rfl, zero_lit_value.1, zero_lit_value.1, ?_, ?_⟩
  · show value (0.0 : Float).toBits ≤ 0
    rw [zero_lit_value.2]
  · show (0 : ℝ) ≤ value (0.0 : Float).toBits
    rw [zero_lit_value.2]

theorem zeroJet_jetOn (a b : ℝ) : JetOn zeroJet a b fun _ => 0 :=
  jetOn_const (J := zeroJet) zero_contains zero_contains zero_contains a b

/-- On cell `i`, an accepted `spectralCell` for output channel `c` encloses
`Σ_j Re S_cj` for every family of coefficients `ζ j` that lie in channel `j`'s intervals. -/
theorem spectralCell_sound {xs P relo rehi imlo imhi : Array Float} {L : Float}
    {offR cin cout K c i : UInt64} (hcin : cin.toNat ≤ 256) (hcout : cout.toNat ≤ 256)
    (hK : K.toNat ≤ 1024) (hc : c.toNat < cout.toNat) (hoff : offR.toNat ≤ 2 ^ 41)
    (hacc : Accepted (spectralCell Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi xs L P offR cin cout K relo rehi imlo imhi c i))
    {ζ : ℕ → ℤ → ℂ}
    (hζ : ∀ j < cin.toNat, CoeffIn
      (LeanExe.build (2 * K + 1) fun k => relo[(UInt64.ofNat j * (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => rehi[(UInt64.ofNat j * (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => imlo[(UInt64.ofNat j * (2 * K + 1) + k).toNat]!)
      (LeanExe.build (2 * K + 1) fun k => imhi[(UInt64.ofNat j * (2 * K + 1) + k).toNat]!)
      K.toNat (ζ j)) :
    JetOn (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L P offR cin cout K relo rehi imlo imhi c i)
      (value xs[i.toNat]!.toBits) (value xs[(i + 1).toNat]!.toBits)
      (fun x => ∑ j ∈ Finset.range cin.toNat,
        (spectralSum (value L.toBits) K.toNat
          (multAt P (offR.toNat + (c.toNat * cin.toNat + j) * (2 * K.toNat + 1))
            (offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
              (c.toNat * cin.toNat + j) * (2 * K.toNat + 1)) K.toNat) (ζ j) 0 x).re) := by
  have hm : (2 * K + 1).toNat = 2 * K.toNat + 1 :=
    Library.Numerics.Integration.Fourier.count_toNat (by omega)
  have hb : ∀ f : UInt64 → Float, (LeanExe.build (2 * K + 1) f).size = 2 * K.toNat + 1 :=
    fun f => by rw [LeanExe.Dialect.build_size, hm]
  have hcc : c.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul (by omega) hcin
  have hoc : cout.toNat * cin.toNat * (2 * K.toNat + 1) ≤ 256 * 256 * 2049 :=
    Nat.mul_le_mul (Nat.mul_le_mul hcout hcin) (by omega)
  set a := value xs[i.toNat]!.toBits
  set b := value xs[(i + 1).toNat]!.toBits
  let g : ℕ → ℝ → ℝ := fun j x =>
    (spectralSum (value L.toBits) K.toNat
      (multAt P (offR.toNat + (c.toNat * cin.toNat + j) * (2 * K.toNat + 1))
        (offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
          (c.toNat * cin.toNat + j) * (2 * K.toNat + 1)) K.toNat) (ζ j) 0 x).re
  show JetOn (LeanExe.loop cin zeroJet fun j acc =>
      jetAdd acc (spectralJetWith Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi L xs[i.toNat]! xs[(i + 1).toNat]!
        (LeanExe.build (2 * K + 1) fun k => P[(offR + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k =>
          P[(offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => relo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => rehi[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imlo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imhi[(j * (2 * K + 1) + k).toNat]!)).re) a b
      (fun x => ∑ j ∈ Finset.range cin.toNat, g j x)
  refine (LeanExe.Dialect.loop_induction (n := cin) (init := zeroJet)
    (P := fun k acc => Accepted acc → JetOn acc a b fun x => ∑ j ∈ Finset.range k, g j x)
    (fun _ => by simpa using zeroJet_jetOn a b) ?_) hacc
  intro k acc hk ih h
  obtain ⟨-, -, hT, -⟩ := jetAdd_sound acc _
  obtain ⟨hA, hB, hon, -⟩ := hT h
  have h1 := ih (accepted_of_valid hA)
  rw [spectralJetWith_eq] at hB ⊢
  set rre := LeanExe.build (2 * K + 1) fun q =>
    P[(offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!
  set rim := LeanExe.build (2 * K + 1) fun q =>
    P[(offR + cout * cin * (2 * K + 1) + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!
  set zrl := LeanExe.build (2 * K + 1) fun q => relo[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
  set zrh := LeanExe.build (2 * K + 1) fun q => rehi[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
  set zil := LeanExe.build (2 * K + 1) fun q => imlo[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
  set zih := LeanExe.build (2 * K + 1) fun q => imhi[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
  have spec := (spectralJet_spec L xs[i.toNat]! xs[(i + 1).toNat]! rre rim zrl zrh zil zih
    (by rw [hb]; omega) (by rw [hb]; omega) (by rw [hb]; omega) (by rw [hb]; omega)
    (by rw [hb]; omega) (by rw [hb]; omega)).2.2.2 (ζ k)
    (by rw [hb, show (2 * K.toNat + 1) / 2 = K.toNat by omega]; exact hζ k hk)
  have h2 := spec.2.1 (accepted_of_valid hB)
  rw [hb, show (2 * K.toNat + 1) / 2 = K.toNat by omega] at h2
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have e : (fun x => (spectralSum (value L.toBits) K.toNat
      (mult (LeanExe.build (2 * K + 1) fun q =>
          P[(offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!)
        (LeanExe.build (2 * K + 1) fun q =>
          P[(offR + cout * cin * (2 * K + 1) + (c * cin + UInt64.ofNat k) * (2 * K + 1) +
            q).toNat]!) K.toNat) (ζ k) 0 x).re) = g k := by
    funext x
    refine congrArg Complex.re (spectralSum_congr (fun q hq => ?_) 0 x)
    rw [Finset.mem_Icc] at hq
    have hqn : (q + K.toNat).toNat < (2 * K + 1).toNat := by rw [hm]; omega
    unfold mult multAt par
    rw [LeanExe.Dialect.build_get hqn, LeanExe.Dialect.build_get hqn]
    have hq' : (UInt64.ofNat (q + K.toNat).toNat).toNat = (q + K.toNat).toNat :=
      ofNat_toNat (by omega)
    have kb : (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) ≤ (256 * 256 + 256) * 2049 :=
      Nat.mul_le_mul (by omega) (by omega)
    have e1 : offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + UInt64.ofNat (q + K.toNat).toNat =
        UInt64.ofNat (offR.toNat + (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) +
          (q + K.toNat).toNat) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat]
      rfl
    have e2 : offR + cout * cin * (2 * K + 1) + (c * cin + UInt64.ofNat k) * (2 * K + 1) +
        UInt64.ofNat (q + K.toNat).toNat =
        UInt64.ofNat (offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
          (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) + (q + K.toNat).toNat) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat]
      rfl
    rw [toNat_of_eq e1 (by omega), toNat_of_eq e2 (by omega)]
  rw [e] at h2
  have hfun : (fun x => ∑ j ∈ Finset.range (k + 1), g j x) =
      (fun x => ∑ j ∈ Finset.range k, g j x) + g k := by
    funext x
    rw [Finset.sum_range_succ]
    rfl
  rw [hfun]
  exact hon a b _ _ h1 h2

end Library.Numerics.Fourier.Fno
