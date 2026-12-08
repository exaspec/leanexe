module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Proof
public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexSpec

@[expose] public section

/-!
Soundness of the complex weighted sum.  `cmul_contains` encloses both parts of a product of
complex intervals by `mul_sound`, `sub_sound`, and `add_sound` of the interval library; the loop
invariant states, for each part, that an accepted partial sum contains the part of
`Σ_{i<k} wᵢ fᵢ` for every weight and value of the first `k` boxes (`complexLoop_sound`); and each
part's widening is that of the real weighted sum.  The two parts are accepted or rejected
independently.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)

/-! ### The check -/

theorem validComplex_iff {wrl wrh wil wih frl frh fil fih : Array Float} {rre rim : Float}
    (h1 : wrl.size < 2 ^ 64) (h2 : wrh.size < 2 ^ 64) (h3 : wil.size < 2 ^ 64)
    (h4 : wih.size < 2 ^ 64) (h5 : frl.size < 2 ^ 64) (h6 : frh.size < 2 ^ 64)
    (h7 : fil.size < 2 ^ 64) (h8 : fih.size < 2 ^ 64) :
    validComplex wrl wrh wil wih frl frh fil fih rre rim = true ↔
      ValidComplex wrl wrh wil wih frl frh fil fih rre rim := by
  unfold validComplex ValidComplex
  by_cases hs : (wil.size.toUInt64 == wrl.size.toUInt64) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, validSum_iff h1 h2 h5 h6, validSum_iff h3 h4 h7 h8]
    have e := size_eq_of_toUInt64 h3 h1 hs
    exact ⟨fun ⟨a, b⟩ => ⟨e, a, b⟩, fun ⟨_, a, b⟩ => ⟨a, b⟩⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro e
    exact absurd (by rw [e]; simp) hs

/-! ### One product -/

/-- An accepted real part of a product of complex intervals with finite ends contains
`x u - y v` for every `x`, `y`, `u`, `v` of `a`, `b`, `c`, `d`. -/
theorem cmul_re_contains {a b c d : Interval} (h : (cmul a b c d).1.status = 0) {x y u v : ℝ}
    (ha : Contains a x) (hb : Contains b y) (hc : Contains c u) (hd : Contains d v) :
    Contains (cmul a b c d).1 (x * u - y * v) := by
  obtain ⟨s1, s2, hsub⟩ := sub_sound h
  exact hsub _ _ ((mul_sound s1).2.2 x u ha hc) ((mul_sound s2).2.2 y v hb hd)

/-- An accepted imaginary part of a product of complex intervals contains `x v + y u`. -/
theorem cmul_im_contains {a b c d : Interval} (h : (cmul a b c d).2.status = 0) {x y u v : ℝ}
    (ha : Contains a x) (hb : Contains b y) (hc : Contains c u) (hd : Contains d v) :
    Contains (cmul a b c d).2 (x * v + y * u) := by
  obtain ⟨s1, s2, hadd⟩ := add_sound h
  exact hadd _ _ ((mul_sound s1).2.2 x v ha hd) ((mul_sound s2).2.2 y u hb hc)

/-! ### The loop -/

/-- The finiteness of the eight arrays' elements, which valid input gives. -/
def FiniteParts (wrl wrh wil wih frl frh fil fih : Array Float) : Prop :=
  ∀ j < wrl.size, Finite wrl[j]!.toBits ∧ Finite wrh[j]!.toBits ∧ Finite wil[j]!.toBits ∧
    Finite wih[j]!.toBits ∧ Finite frl[j]!.toBits ∧ Finite frh[j]!.toBits ∧
    Finite fil[j]!.toBits ∧ Finite fih[j]!.toBits

/-- The weights' and values' parts `a`, `b`, `c`, `d` lie in the first `k` boxes. -/
def InParts (wrl wrh wil wih frl frh fil fih : Array Float) (k : ℕ) (a b c d : ℕ → ℝ) : Prop :=
  ∀ i < k, (value wrl[i]!.toBits ≤ a i ∧ a i ≤ value wrh[i]!.toBits) ∧
    (value wil[i]!.toBits ≤ b i ∧ b i ≤ value wih[i]!.toBits) ∧
    (value frl[i]!.toBits ≤ c i ∧ c i ≤ value frh[i]!.toBits) ∧
    (value fil[i]!.toBits ≤ d i ∧ d i ≤ value fih[i]!.toBits)

theorem complexLoop_eq (wrl wrh wil wih frl frh fil fih : Array Float) :
    complexLoop wrl wrh wil wih frl frh fil fih =
      LeanExe.loop wrl.size.toUInt64 ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval))
        fun j s =>
          (add s.1 (cmul ⟨0, wrl[j.toNat]!, wrh[j.toNat]!⟩ ⟨0, wil[j.toNat]!, wih[j.toNat]!⟩
            ⟨0, frl[j.toNat]!, frh[j.toNat]!⟩ ⟨0, fil[j.toNat]!, fih[j.toNat]!⟩).1,
           add s.2 (cmul ⟨0, wrl[j.toNat]!, wrh[j.toNat]!⟩ ⟨0, wil[j.toNat]!, wih[j.toNat]!⟩
            ⟨0, frl[j.toNat]!, frh[j.toNat]!⟩ ⟨0, fil[j.toNat]!, fih[j.toNat]!⟩).2) := rfl

/-- **The loop invariant.**  Each accepted part after `k` terms contains that part of
`Σ_{i<k} wᵢ fᵢ` for every weight `aᵢ + i bᵢ` and value `cᵢ + i dᵢ` of the first `k` boxes. -/
theorem complexLoop_sound {wrl wrh wil wih frl frh fil fih : Array Float}
    (hn : wrl.size < 2 ^ 64) (hf : FiniteParts wrl wrh wil wih frl frh fil fih) :
    let s := complexLoop wrl wrh wil wih frl frh fil fih
    (s.1.status = 0 → ∀ a b c d : ℕ → ℝ, InParts wrl wrh wil wih frl frh fil fih wrl.size a b c d →
      Contains s.1 (∑ i ∈ Finset.range wrl.size, (a i * c i - b i * d i))) ∧
    (s.2.status = 0 → ∀ a b c d : ℕ → ℝ, InParts wrl wrh wil wih frl frh fil fih wrl.size a b c d →
      Contains s.2 (∑ i ∈ Finset.range wrl.size, (a i * d i + b i * c i))) := by
  dsimp only
  rw [complexLoop_eq]
  have := LeanExe.Dialect.loop_induction (n := wrl.size.toUInt64)
    (init := ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval)))
    (f := fun j s =>
          (add s.1 (cmul ⟨0, wrl[j.toNat]!, wrh[j.toNat]!⟩ ⟨0, wil[j.toNat]!, wih[j.toNat]!⟩
            ⟨0, frl[j.toNat]!, frh[j.toNat]!⟩ ⟨0, fil[j.toNat]!, fih[j.toNat]!⟩).1,
           add s.2 (cmul ⟨0, wrl[j.toNat]!, wrh[j.toNat]!⟩ ⟨0, wil[j.toNat]!, wih[j.toNat]!⟩
            ⟨0, frl[j.toNat]!, frh[j.toNat]!⟩ ⟨0, fil[j.toNat]!, fih[j.toNat]!⟩).2))
    (fun k s =>
      (s.1.status = 0 → ∀ a b c d : ℕ → ℝ, InParts wrl wrh wil wih frl frh fil fih k a b c d →
        Contains s.1 (∑ i ∈ Finset.range k, (a i * c i - b i * d i))) ∧
      (s.2.status = 0 → ∀ a b c d : ℕ → ℝ, InParts wrl wrh wil wih frl frh fil fih k a b c d →
        Contains s.2 (∑ i ∈ Finset.range k, (a i * d i + b i * c i))))
    (by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨fun _ _ _ _ _ _ => ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le,
        zero_lit_value.2.ge⟩, fun _ _ _ _ _ _ => ⟨rfl, zero_lit_value.1, zero_lit_value.1,
        zero_lit_value.2.le, zero_lit_value.2.ge⟩⟩)
    (fun k s hk ih => by
      rw [toNat_toUInt64 hn] at hk
      rw [ofNat_toNat (hk.trans hn)]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf k hk
      refine ⟨fun hs a b c d hz => ?_, fun hs a b c d hz => ?_⟩
      · obtain ⟨h1, h2, hadd⟩ := add_sound hs
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hz k (by omega)
        rw [Finset.sum_range_succ]
        exact hadd _ _ (ih.1 h1 a b c d fun i hi => hz i (by omega))
          (cmul_re_contains h2 ⟨rfl, f1, f2, a1, a2⟩ ⟨rfl, f3, f4, b1, b2⟩ ⟨rfl, f5, f6, c1, c2⟩
            ⟨rfl, f7, f8, d1, d2⟩)
      · obtain ⟨h1, h2, hadd⟩ := add_sound hs
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hz k (by omega)
        rw [Finset.sum_range_succ]
        exact hadd _ _ (ih.2 h1 a b c d fun i hi => hz i (by omega))
          (cmul_im_contains h2 ⟨rfl, f1, f2, a1, a2⟩ ⟨rfl, f3, f4, b1, b2⟩ ⟨rfl, f5, f6, c1, c2⟩
            ⟨rfl, f7, f8, d1, d2⟩))
  rwa [toNat_toUInt64 hn] at this

/-! ### The result -/

theorem complexWeightedSum_eq (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float) :
    complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim =
      if validComplex wrl wrh wil wih frl frh fil fih rre rim then
        (widen (complexLoop wrl wrh wil wih frl frh fil fih).1 rre,
          widen (complexLoop wrl wrh wil wih frl frh fil fih).2 rim)
      else (⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩) := rfl

/-- The status of each part is 0, 1, or 3, and it is 3 exactly when the input check fails. -/
theorem complexWeightedSum_status (wrl wrh wil wih frl frh fil fih : Array Float)
    (rre rim : Float) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    (res.1.status = 0 ∨ res.1.status = 1 ∨ res.1.status = 3) ∧
      (res.2.status = 0 ∨ res.2.status = 1 ∨ res.2.status = 3) ∧
      (res.1.status = 3 ↔ validComplex wrl wrh wil wih frl frh fil fih rre rim = false) ∧
      (res.2.status = 3 ↔ validComplex wrl wrh wil wih frl frh fil fih rre rim = false) := by
  dsimp only
  rw [complexWeightedSum_eq]
  cases hv : validComplex wrl wrh wil wih frl frh fil fih rre rim
  · simp
  · simp only [ite_true, Bool.true_eq_false, iff_false]
    rcases add_status (complexLoop wrl wrh wil wih frl frh fil fih).1 ⟨0, -rre, rre⟩ with h | h <;>
    rcases add_status (complexLoop wrl wrh wil wih frl frh fil fih).2 ⟨0, -rim, rim⟩ with h' | h' <;>
      simp [widen_eq, h, h']

/-- **The status of invalid input.**  For arrays of fewer than `2^64` elements, each part has
status 3 exactly when the input is not `ValidComplex`. -/
theorem complexWeightedSum_invalid_iff {wrl wrh wil wih frl frh fil fih : Array Float}
    {rre rim : Float} (h1 : wrl.size < 2 ^ 64) (h2 : wrh.size < 2 ^ 64) (h3 : wil.size < 2 ^ 64)
    (h4 : wih.size < 2 ^ 64) (h5 : frl.size < 2 ^ 64) (h6 : frh.size < 2 ^ 64)
    (h7 : fil.size < 2 ^ 64) (h8 : fih.size < 2 ^ 64) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    (res.1.status = 3 ↔ ¬ValidComplex wrl wrh wil wih frl frh fil fih rre rim) ∧
      (res.2.status = 3 ↔ ¬ValidComplex wrl wrh wil wih frl frh fil fih rre rim) := by
  obtain ⟨-, -, e1, e2⟩ := complexWeightedSum_status wrl wrh wil wih frl frh fil fih rre rim
  rw [← validComplex_iff h1 h2 h3 h4 h5 h6 h7 h8]
  exact ⟨e1.trans (by simp), e2.trans (by simp)⟩

/-- The real parts of a complex vector, extended by 0 past `n`. -/
noncomputable def reExt {n : ℕ} (w : Fin n → ℂ) : ℕ → ℝ := ext fun j => (w j).re

/-- The imaginary parts of a complex vector, extended by 0 past `n`. -/
noncomputable def imExt {n : ℕ} (w : Fin n → ℂ) : ℕ → ℝ := ext fun j => (w j).im

theorem sum_re_ext {n : ℕ} (w f : Fin n → ℂ) :
    (∑ j, w j * f j).re =
      ∑ i ∈ Finset.range n, (reExt w i * reExt f i - imExt w i * imExt f i) := by
  rw [sum_re, ← Fin.sum_univ_eq_sum_range (fun i => reExt w i * reExt f i - imExt w i * imExt f i)]
  simp [reExt, imExt, ext]

theorem sum_im_ext {n : ℕ} (w f : Fin n → ℂ) :
    (∑ j, w j * f j).im =
      ∑ i ∈ Finset.range n, (reExt w i * imExt f i + imExt w i * reExt f i) := by
  rw [sum_im, ← Fin.sum_univ_eq_sum_range (fun i => reExt w i * imExt f i + imExt w i * reExt f i)]
  simp [reExt, imExt, ext]

theorem inParts_of_boxes {wrl wrh wil wih frl frh fil fih : Array Float} {w f : Fin wrl.size → ℂ}
    (hw : InBox w (vec wrl.size wrl) (vec wrl.size wrh) (vec wrl.size wil) (vec wrl.size wih))
    (hf : InBox f (vec wrl.size frl) (vec wrl.size frh) (vec wrl.size fil) (vec wrl.size fih)) :
    InParts wrl wrh wil wih frl frh fil fih wrl.size (reExt w) (imExt w) (reExt f) (imExt f) :=
  fun i hi => by
    simp only [reExt, imExt, ext, hi, dite_true]
    exact ⟨⟨hw.1.1 ⟨i, hi⟩, hw.1.2 ⟨i, hi⟩⟩, ⟨hw.2.1 ⟨i, hi⟩, hw.2.2 ⟨i, hi⟩⟩,
      ⟨hf.1.1 ⟨i, hi⟩, hf.1.2 ⟨i, hi⟩⟩, ⟨hf.2.1 ⟨i, hi⟩, hf.2.2 ⟨i, hi⟩⟩⟩

/-- **Soundness.**  An accepted real part comes from valid input and contains the real part of
every complex `I` whose real part lies within `rre` of that of `Σⱼ wⱼ fⱼ`, for every weight and
value of the boxes; an accepted imaginary part likewise with `rim`. -/
theorem complexWeightedSum_sound {wrl wrh wil wih frl frh fil fih : Array Float} {rre rim : Float}
    (h1 : wrl.size < 2 ^ 64) (h2 : wrh.size < 2 ^ 64) (h3 : wil.size < 2 ^ 64)
    (h4 : wih.size < 2 ^ 64) (h5 : frl.size < 2 ^ 64) (h6 : frh.size < 2 ^ 64)
    (h7 : fil.size < 2 ^ 64) (h8 : fih.size < 2 ^ 64) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    let n := wrl.size
    let WB := fun w : Fin n → ℂ => InBox w (vec n wrl) (vec n wrh) (vec n wil) (vec n wih)
    let FB := fun f : Fin n → ℂ => InBox f (vec n frl) (vec n frh) (vec n fil) (vec n fih)
    (res.1.status = 0 → ValidComplex wrl wrh wil wih frl frh fil fih rre rim ∧
      ∀ w, WB w → ∀ f, FB f → ∀ I : ℂ, |I.re - (∑ j, w j * f j).re| ≤ value rre.toBits →
        Contains res.1 I.re) ∧
    (res.2.status = 0 → ValidComplex wrl wrh wil wih frl frh fil fih rre rim ∧
      ∀ w, WB w → ∀ f, FB f → ∀ I : ℂ, |I.im - (∑ j, w j * f j).im| ≤ value rim.toBits →
        Contains res.2 I.im) := by
  intro res n WB FB
  have hvalid : res.1.status = 0 ∨ res.2.status = 0 →
      validComplex wrl wrh wil wih frl frh fil fih rre rim = true := fun h => by
    by_contra hv
    simp only [Bool.not_eq_true] at hv
    obtain ⟨-, -, e1, e2⟩ := complexWeightedSum_status wrl wrh wil wih frl frh fil fih rre rim
    rcases h with h | h
    · have := e1.mpr hv; rw [h] at this; exact absurd this (by decide)
    · have := e2.mpr hv; rw [h] at this; exact absurd this (by decide)
  have parts : validComplex wrl wrh wil wih frl frh fil fih rre rim = true →
      ValidComplex wrl wrh wil wih frl frh fil fih rre rim ∧
        FiniteParts wrl wrh wil wih frl frh fil fih ∧
        res = (widen (complexLoop wrl wrh wil wih frl frh fil fih).1 rre,
          widen (complexLoop wrl wrh wil wih frl frh fil fih).2 rim) := fun hv => by
    have hV := (validComplex_iff h1 h2 h3 h4 h5 h6 h7 h8).mp hv
    refine ⟨hV, fun j hj => ?_, ?_⟩
    · obtain ⟨e, ⟨_, _, _, _, _, ha⟩, ⟨_, _, _, _, _, hb⟩⟩ := hV
      obtain ⟨f1, f2, f5, f6, -⟩ := ha j hj
      obtain ⟨f3, f4, f7, f8, -⟩ := hb j (by omega)
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
    · show complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim = _
      rw [complexWeightedSum_eq, ite_eq_left hv]
  have hloop := complexLoop_sound (wrh := wrh) (wil := wil) (wih := wih) (frl := frl) (frh := frh)
    (fil := fil) (fih := fih) h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hV, hf, hres⟩ := parts (hvalid (.inl h))
    rw [hres] at h ⊢
    refine ⟨hV, fun w hw f hfb I hI => ?_⟩
    have hs : (complexLoop wrl wrh wil wih frl frh fil fih).1.status = 0 := by
      rw [widen_eq] at h; exact (add_sound h).1
    have hc := (hloop hf).1 hs _ _ _ _ (inParts_of_boxes hw hfb)
    rw [← sum_re_ext] at hc
    exact widen_contains h hV.2.1.2.2.2.1 hc hI
  · obtain ⟨hV, hf, hres⟩ := parts (hvalid (.inr h))
    rw [hres] at h ⊢
    refine ⟨hV, fun w hw f hfb I hI => ?_⟩
    have hs : (complexLoop wrl wrh wil wih frl frh fil fih).2.status = 0 := by
      rw [widen_eq] at h; exact (add_sound h).1
    have hc := (hloop hf).2 hs _ _ _ _ (inParts_of_boxes hw hfb)
    rw [← sum_im_ext] at hc
    exact widen_contains h hV.2.2.2.2.2.1 hc hI

/-- The boxes of valid input are ordered. -/
theorem cboxes_of_valid {wrl wrh wil wih frl frh fil fih : Array Float} {rre rim : Float}
    (hV : ValidComplex wrl wrh wil wih frl frh fil fih rre rim) :
    vec wrl.size wrl ≤ vec wrl.size wrh ∧ vec wrl.size wil ≤ vec wrl.size wih ∧
      vec wrl.size frl ≤ vec wrl.size frh ∧ vec wrl.size fil ≤ vec wrl.size fih := by
  obtain ⟨e, ha, hb⟩ := hV
  obtain ⟨b1, b2⟩ := boxes_of_valid ha
  obtain ⟨b3, b4⟩ := boxes_of_valid hb
  rw [e] at b3 b4
  exact ⟨b1, b3, b2, b4⟩

/-- **The exact range, widened.**  An accepted real part has finite ordered ends, its lower end at
most `reLow - rre` and its upper end at least `reHigh + rre`; an accepted imaginary part likewise
with `imLow`, `imHigh`, and `rim`. -/
theorem complexWeightedSum_ends {wrl wrh wil wih frl frh fil fih : Array Float} {rre rim : Float}
    (h1 : wrl.size < 2 ^ 64) (h2 : wrh.size < 2 ^ 64) (h3 : wil.size < 2 ^ 64)
    (h4 : wih.size < 2 ^ 64) (h5 : frl.size < 2 ^ 64) (h6 : frh.size < 2 ^ 64)
    (h7 : fil.size < 2 ^ 64) (h8 : fih.size < 2 ^ 64) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    let n := wrl.size
    let a := vec n wrl
    let b := vec n wrh
    let c := vec n wil
    let d := vec n wih
    let e := vec n frl
    let f := vec n frh
    let g := vec n fil
    let h := vec n fih
    (res.1.status = 0 → Finite res.1.lo.toBits ∧ Finite res.1.hi.toBits ∧
      value res.1.lo.toBits ≤ value res.1.hi.toBits ∧
      value res.1.lo.toBits ≤ reLow a b c d e f g h - value rre.toBits ∧
      reHigh a b c d e f g h + value rre.toBits ≤ value res.1.hi.toBits) ∧
    (res.2.status = 0 → Finite res.2.lo.toBits ∧ Finite res.2.hi.toBits ∧
      value res.2.lo.toBits ≤ value res.2.hi.toBits ∧
      value res.2.lo.toBits ≤ imLow a b c d e f g h - value rim.toBits ∧
      imHigh a b c d e f g h + value rim.toBits ≤ value res.2.hi.toBits) := by
  intro res n a b c d e f g h
  obtain ⟨s1, s2⟩ := complexWeightedSum_sound h1 h2 h3 h4 h5 h6 h7 h8 (rre := rre) (rim := rim)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hV, hc⟩ := s1 h0
    obtain ⟨o1, o2, o3, o4⟩ := cboxes_of_valid hV
    have hr := hV.2.1.2.2.2.2.1
    obtain ⟨w1, f1, hw1, hf1, e1⟩ := exists_reLow o1 o2 o3 o4
    obtain ⟨w2, f2, hw2, hf2, e2⟩ := exists_reHigh o1 o2 o3 o4
    have c1 := hc w1 hw1 f1 hf1 ⟨(∑ j, w1 j * f1 j).re - value rre.toBits, 0⟩ (by
      show |(∑ j, w1 j * f1 j).re - value rre.toBits - (∑ j, w1 j * f1 j).re| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr])
    have c2 := hc w2 hw2 f2 hf2 ⟨(∑ j, w2 j * f2 j).re + value rre.toBits, 0⟩ (by
      show |(∑ j, w2 j * f2 j).re + value rre.toBits - (∑ j, w2 j * f2 j).re| ≤ _
      rw [add_sub_cancel_left, abs_of_nonneg hr])
    simp only [e1, e2] at c1 c2
    exact ⟨c1.2.1, c1.2.2.1, c1.2.2.2.1.trans c1.2.2.2.2, c1.2.2.2.1, c2.2.2.2.2⟩
  · obtain ⟨hV, hc⟩ := s2 h0
    obtain ⟨o1, o2, o3, o4⟩ := cboxes_of_valid hV
    have hr := hV.2.2.2.2.2.2.1
    obtain ⟨w1, f1, hw1, hf1, e1⟩ := exists_imLow o1 o2 o3 o4
    obtain ⟨w2, f2, hw2, hf2, e2⟩ := exists_imHigh o1 o2 o3 o4
    have c1 := hc w1 hw1 f1 hf1 ⟨0, (∑ j, w1 j * f1 j).im - value rim.toBits⟩ (by
      show |(∑ j, w1 j * f1 j).im - value rim.toBits - (∑ j, w1 j * f1 j).im| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr])
    have c2 := hc w2 hw2 f2 hf2 ⟨0, (∑ j, w2 j * f2 j).im + value rim.toBits⟩ (by
      show |(∑ j, w2 j * f2 j).im + value rim.toBits - (∑ j, w2 j * f2 j).im| ≤ _
      rw [add_sub_cancel_left, abs_of_nonneg hr])
    simp only [e1, e2] at c1 c2
    exact ⟨c1.2.1, c1.2.2.1, c1.2.2.2.1.trans c1.2.2.2.2, c1.2.2.2.1, c2.2.2.2.2⟩

end Library.Numerics.LinearAlgebra.Interval.Contraction
