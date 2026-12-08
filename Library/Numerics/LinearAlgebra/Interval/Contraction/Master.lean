module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Contraction.Accept
public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexAccept
public import Verified.Master

@[expose] public section

/-!
The master theorems of the certified weighted sums: the exports of `compiled.module`, called from a
ready store on any arrays and remainders, return without a trap and without allocating intervals
whose statuses and ends the theorems relate to the specifications of `Spec.lean` and
`ComplexSpec.lean`.  An array
in memory has fewer than `2^29` elements, which gives the size conditions of the distance and
acceptance theorems.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem weightedSum_export :
    ({ name := "weightedSum", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The statement of `weightedSum_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem weightedSum_spec (wlo whi flo fhi : Array Float) (r : Float) (h1 : wlo.size < 2 ^ 29)
    (h2 : whi.size < 2 ^ 29) (h3 : flo.size < 2 ^ 29) (h4 : fhi.size < 2 ^ 29) :
    let res := weightedSum wlo whi flo fhi r
    let n := wlo.size
    let wl := vec n wlo
    let wh := vec n whi
    let fl := vec n flo
    let fh := vec n fhi
    let R := value r.toBits
    (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
    (res.status = 3 ↔ ¬ValidSum wlo whi flo fhi r) ∧
    (res.status = 0 → ValidSum wlo whi flo fhi r ∧ Finite res.lo.toBits ∧ Finite res.hi.toBits ∧
      value res.lo.toBits ≤ value res.hi.toBits ∧
      value res.lo.toBits ≤ sumLow wl wh fl fh - R ∧
      sumHigh wl wh fl fh + R ≤ value res.hi.toBits ∧
      (∀ w ∈ Set.Icc wl wh, ∀ f ∈ Set.Icc fl fh, ∀ I : ℝ, |I - w ⬝ᵥ f| ≤ R → Contains res I) ∧
      |value res.lo.toBits - (sumLow wl wh fl fh - R)| ≤
        (n + 1) * ((sumMag wl wh fl fh + R) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value res.hi.toBits - (sumHigh wl wh fl fh + R)| ≤
        (n + 1) * ((sumMag wl wh fl fh + R) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (res.status = 1 → ValidSum wlo whi flo fhi r ∧ 2 ^ 898 < sumMag wl wh fl fh + R) ∧
    (ValidSum wlo whi flo fhi r → sumMag wl wh fl fh + R ≤ 2 ^ 898 → res.status = 0) := by
  intro res n wl wh fl fh R
  have g1 : wlo.size < 2 ^ 64 := h1.trans (by norm_num)
  have g2 : whi.size < 2 ^ 64 := h2.trans (by norm_num)
  have g3 : flo.size < 2 ^ 64 := h3.trans (by norm_num)
  have g4 : fhi.size < 2 ^ 64 := h4.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := weightedSum_status wlo whi flo fhi r
  have h3' : res.status = 3 ↔ ¬ValidSum wlo whi flo fhi r := by
    rw [h3s, ← validSum_iff g1 g2 g3 g4]
    simp
  have hacc : ValidSum wlo whi flo fhi r → sumMag wl wh fl fh + R ≤ 2 ^ 898 → res.status = 0 :=
    fun hV hm => weightedSum_accepts h1 hV hm
  refine ⟨hs, h3', fun h0 => ?_, fun h1' => ?_, hacc⟩
  · obtain ⟨hV, hc⟩ := weightedSum_sound g1 g2 g3 g4 h0
    obtain ⟨f1, f2, o, b1, b2⟩ := weightedSum_ends g1 g2 g3 g4 h0
    obtain ⟨d1, d2⟩ := weightedSum_near h1 g2 g3 g4 h0
    exact ⟨hV, f1, f2, o, b1, b2, hc, d1, d2⟩
  · have hV : ValidSum wlo whi flo fhi r := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1'] at this
      exact absurd this (by decide)
    refine ⟨hV, lt_of_not_ge fun hm => ?_⟩
    have := hacc hV hm
    rw [h1'] at this
    exact absurd this (by decide)

/-- **The certified weighted sum.**  The export `weightedSum`, called on arrays `wlo`, `whi`, `flo`,
and `fhi` of binary64 words and a binary64 remainder `r`, returns without a trap and without
allocating an interval `res` with status 0, 1, or 3; status 3 exactly when the input is not
`ValidSum`.  Write `n` for the length of `wlo`, `[wl, wh]` and `[fl, fh]` for the boxes of weights
and values that the arrays give, and `S = sumMag` for `Σⱼ max(|wlⱼ|, |whⱼ|) max(|flⱼ|, |fhⱼ|)`.  An
accepted `res` comes from valid input, has finite ordered ends beyond `sumLow - r` and
`sumHigh + r`, and contains every real `I` within `r` of `w ⬝ᵥ f` for every `w` and `f` of the
boxes, the conditional composition of a quadrature rule; the lower end lies within
`(n + 1) ((S + r) 2^-49 + 2^-1071)` of `sumLow - r` and the upper end within that distance of
`sumHigh + r`.  Status 1 comes from valid
input with `S + r > 2^898`, and valid input with `S + r ≤ 2^898` is accepted. -/
theorem weightedSum_master :
    Verified.Master compiled.module compiled.tables "weightedSum" (fun _ => 0)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Float => True)
      (fun x (res : Interval) =>
        let wlo := x.1
        let whi := x.2.1
        let flo := x.2.2.1
        let fhi := x.2.2.2.1
        let r := x.2.2.2.2
        let n := wlo.size
        let wl := vec n wlo
        let wh := vec n whi
        let fl := vec n flo
        let fh := vec n fhi
        let R := value r.toBits
        (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
        (res.status = 3 ↔ ¬ValidSum wlo whi flo fhi r) ∧
        (res.status = 0 → ValidSum wlo whi flo fhi r ∧ Finite res.lo.toBits ∧
          Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
          value res.lo.toBits ≤ sumLow wl wh fl fh - R ∧
          sumHigh wl wh fl fh + R ≤ value res.hi.toBits ∧
          (∀ w ∈ Set.Icc wl wh, ∀ f ∈ Set.Icc fl fh, ∀ I : ℝ, |I - w ⬝ᵥ f| ≤ R → Contains res I) ∧
          |value res.lo.toBits - (sumLow wl wh fl fh - R)| ≤
            (n + 1) * ((sumMag wl wh fl fh + R) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
          |value res.hi.toBits - (sumHigh wl wh fl fh + R)| ≤
            (n + 1) * ((sumMag wl wh fl fh + R) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
        (res.status = 1 → ValidSum wlo whi flo fhi r ∧ 2 ^ 898 < sumMag wl wh fl fh + R) ∧
        (ValidSum wlo whi flo fhi r → sumMag wl wh fl fh + R ≤ 2 ^ 898 → res.status = 0)) :=
  .of_trapFree (.ofA compiled.weightedSum.trapFree) nofun weightedSum_export
    (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by
      obtain ⟨wlo, whi, flo, fhi, r⟩ := x
      rwa [compiled.weightedSum.bound_eq] at h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      weightedSum_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

theorem complexWeightedSum_export :
    ({ name := "complexWeightedSum", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The relation of `complexWeightedSum_master` between the input and the result `res`.  Write `n`
for the length of `wrl`, `[Wrl, Wrh] + i [Wil, Wih]` for the box of weights and
`[Frl, Frh] + i [Fil, Fih]` for the box of values that the arrays give, and `Rre`, `Rim` for the
remainders.  Each part has status 0, 1, or 3, and status 3 exactly when the input is not
`ValidComplex`.  An accepted real part comes from valid input, has finite ordered ends beyond
`reLow - Rre` and `reHigh + Rre`, contains the real part of every complex `I` whose real part lies
within `Rre` of that of `Σⱼ wⱼ fⱼ`, for every `w` and `f` of the boxes, and has its lower end within
`(n + 1) ((reMag + Rre) 2^-49 + 2^-1071)` of `reLow - Rre` and its upper end within that distance of
`reHigh + Rre`; an accepted imaginary
part likewise with `imLow`, `imHigh`, `imMag`, and `Rim`.  Status 1 of a part comes from valid input
whose magnitude plus remainder exceeds `2^898`, and valid input with a part's magnitude plus
remainder at most `2^898` gives that part status 0.  When both parts are accepted they contain the
parts of every `I` within `Rre` and `Rim` of `Σⱼ wⱼ fⱼ` in the complex norm. -/
def ComplexSumSpec (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float)
    (res : Interval × Interval) : Prop :=
  let n := wrl.size
  let Wrl := vec n wrl
  let Wrh := vec n wrh
  let Wil := vec n wil
  let Wih := vec n wih
  let Frl := vec n frl
  let Frh := vec n frh
  let Fil := vec n fil
  let Fih := vec n fih
  let Rre := value rre.toBits
  let Rim := value rim.toBits
  let V := ValidComplex wrl wrh wil wih frl frh fil fih rre rim
  let WB := fun w : Fin n → ℂ => InBox w Wrl Wrh Wil Wih
  let FB := fun f : Fin n → ℂ => InBox f Frl Frh Fil Fih
  (res.1.status = 0 ∨ res.1.status = 1 ∨ res.1.status = 3) ∧
  (res.2.status = 0 ∨ res.2.status = 1 ∨ res.2.status = 3) ∧
  (res.1.status = 3 ↔ ¬V) ∧
  (res.2.status = 3 ↔ ¬V) ∧
  (res.1.status = 0 → V ∧ Finite res.1.lo.toBits ∧ Finite res.1.hi.toBits ∧
    value res.1.lo.toBits ≤ value res.1.hi.toBits ∧
    value res.1.lo.toBits ≤ reLow Wrl Wrh Wil Wih Frl Frh Fil Fih - Rre ∧
    reHigh Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre ≤ value res.1.hi.toBits ∧
    (∀ w, WB w → ∀ f, FB f → ∀ I : ℂ, |I.re - (∑ j, w j * f j).re| ≤ Rre →
      Contains res.1 I.re) ∧
    |value res.1.lo.toBits - (reLow Wrl Wrh Wil Wih Frl Frh Fil Fih - Rre)| ≤
      (n + 1) * ((reMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
    |value res.1.hi.toBits - (reHigh Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre)| ≤
      (n + 1) * ((reMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
  (res.2.status = 0 → V ∧ Finite res.2.lo.toBits ∧ Finite res.2.hi.toBits ∧
    value res.2.lo.toBits ≤ value res.2.hi.toBits ∧
    value res.2.lo.toBits ≤ imLow Wrl Wrh Wil Wih Frl Frh Fil Fih - Rim ∧
    imHigh Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim ≤ value res.2.hi.toBits ∧
    (∀ w, WB w → ∀ f, FB f → ∀ I : ℂ, |I.im - (∑ j, w j * f j).im| ≤ Rim →
      Contains res.2 I.im) ∧
    |value res.2.lo.toBits - (imLow Wrl Wrh Wil Wih Frl Frh Fil Fih - Rim)| ≤
      (n + 1) * ((imMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
    |value res.2.hi.toBits - (imHigh Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim)| ≤
      (n + 1) * ((imMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
  (res.1.status = 1 → V ∧ 2 ^ 898 < reMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre) ∧
  (res.2.status = 1 → V ∧ 2 ^ 898 < imMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim) ∧
  (V → reMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rre ≤ 2 ^ 898 → res.1.status = 0) ∧
  (V → imMag Wrl Wrh Wil Wih Frl Frh Fil Fih + Rim ≤ 2 ^ 898 → res.2.status = 0) ∧
  (res.1.status = 0 → res.2.status = 0 → ∀ w, WB w → ∀ f, FB f → ∀ I : ℂ,
    ‖I - ∑ j, w j * f j‖ ≤ Rre → ‖I - ∑ j, w j * f j‖ ≤ Rim →
      Contains res.1 I.re ∧ Contains res.2 I.im)

/-- `ComplexSumSpec` holds of the native function for arrays of fewer than `2^29` elements. -/
theorem complexWeightedSum_spec (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float)
    (h1 : wrl.size < 2 ^ 29) (h2 : wrh.size < 2 ^ 29) (h3 : wil.size < 2 ^ 29)
    (h4 : wih.size < 2 ^ 29) (h5 : frl.size < 2 ^ 29) (h6 : frh.size < 2 ^ 29)
    (h7 : fil.size < 2 ^ 29) (h8 : fih.size < 2 ^ 29) :
    ComplexSumSpec wrl wrh wil wih frl frh fil fih rre rim
      (complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim) := by
  have g : ∀ {m : ℕ}, m < 2 ^ 29 → m < 2 ^ 64 := fun h => h.trans (by norm_num)
  have hiff := validComplex_iff (rre := rre) (rim := rim) (g h1) (g h2) (g h3) (g h4) (g h5)
    (g h6) (g h7) (g h8)
  obtain ⟨hs1, hs2, e1, e2⟩ := complexWeightedSum_status wrl wrh wil wih frl frh fil fih rre rim
  obtain ⟨c1, c2⟩ := complexWeightedSum_sound (rre := rre) (rim := rim) (g h1) (g h2) (g h3)
    (g h4) (g h5) (g h6) (g h7) (g h8)
  obtain ⟨b1, b2⟩ := complexWeightedSum_ends (rre := rre) (rim := rim) (g h1) (g h2) (g h3)
    (g h4) (g h5) (g h6) (g h7) (g h8)
  obtain ⟨d1, d2⟩ := complexWeightedSum_near (rre := rre) (rim := rim) h1 (g h2) (g h3) (g h4)
    (g h5) (g h6) (g h7) (g h8)
  set res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
  have t1 : res.1.status = 3 ↔ ¬ValidComplex wrl wrh wil wih frl frh fil fih rre rim := by
    rw [e1, ← hiff]; simp
  have t2 : res.2.status = 3 ↔ ¬ValidComplex wrl wrh wil wih frl frh fil fih rre rim := by
    rw [e2, ← hiff]; simp
  have hacc : ValidComplex wrl wrh wil wih frl frh fil fih rre rim → _ :=
    fun hV => complexWeightedSum_accepts h1 hV
  refine ⟨hs1, hs2, t1, t2, fun h0 => ?_, fun h0 => ?_, fun h' => ?_, fun h' => ?_,
    fun hV hm => (hacc hV).1 hm, fun hV hm => (hacc hV).2 hm, ?_⟩
  · obtain ⟨hV, hc⟩ := c1 h0
    obtain ⟨f1, f2, o, l, u⟩ := b1 h0
    obtain ⟨x1, x2⟩ := d1 h0
    exact ⟨hV, f1, f2, o, l, u, hc, x1, x2⟩
  · obtain ⟨hV, hc⟩ := c2 h0
    obtain ⟨f1, f2, o, l, u⟩ := b2 h0
    obtain ⟨x1, x2⟩ := d2 h0
    exact ⟨hV, f1, f2, o, l, u, hc, x1, x2⟩
  · have hV : ValidComplex wrl wrh wil wih frl frh fil fih rre rim := by
      by_contra hn
      have := t1.mpr hn
      rw [h'] at this
      exact absurd this (by decide)
    refine ⟨hV, lt_of_not_ge fun hm => ?_⟩
    have := (hacc hV).1 hm
    rw [h'] at this
    exact absurd this (by decide)
  · have hV : ValidComplex wrl wrh wil wih frl frh fil fih rre rim := by
      by_contra hn
      have := t2.mpr hn
      rw [h'] at this
      exact absurd this (by decide)
    refine ⟨hV, lt_of_not_ge fun hm => ?_⟩
    have := (hacc hV).2 hm
    rw [h'] at this
    exact absurd this (by decide)
  · intro s1 s2 w hw f hf I r1 r2
    exact ⟨(c1 s1).2 w hw f hf I (complex_composition r1).1,
      (c2 s2).2 w hw f hf I (complex_composition r2).2⟩

/-- **The certified complex weighted sum.**  The export `complexWeightedSum`, called on arrays
`wrl`, `wrh`, `wil`, `wih` of the weights' real and imaginary ends, arrays `frl`, `frh`, `fil`,
`fih` of the values' real and imaginary ends, and binary64 remainders `rre` and `rim`, returns
without a trap and without allocating a pair of intervals that satisfies `ComplexSumSpec`: the
conditional composition of a complex quadrature rule with componentwise remainders, and with a
remainder in the complex norm when both parts are accepted. -/
theorem complexWeightedSum_master :
    Verified.Master compiled.module compiled.tables "complexWeightedSum" (fun _ => 0)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
          Array Float × Array Float × Float × Float => True)
      (fun x (res : Interval × Interval) =>
        ComplexSumSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 res) :=
  .of_trapFree (.ofA compiled.complexWeightedSum.trapFree) nofun complexWeightedSum_export
    (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by
      obtain ⟨wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim⟩ := x
      rwa [compiled.complexWeightedSum.bound_eq] at h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, ⟨_, _, _, ⟨_, _, h5⟩, ⟨_, _, _, ⟨_, _, h6⟩,
        ⟨_, _, _, ⟨_, _, h7⟩, ⟨_, _, _, ⟨_, _, h8⟩, _⟩⟩⟩⟩⟩⟩⟩⟩ _ =>
      complexWeightedSum_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)
        (by simpa using h5.values.size_lt_memory32) (by simpa using h6.values.size_lt_memory32)
        (by simpa using h7.values.size_lt_memory32) (by simpa using h8.values.size_lt_memory32)

#print axioms weightedSum_master
#print axioms weightedSum_sound
#print axioms weightedSum_invalid_iff
#print axioms weightedSum_ends
#print axioms weightedSum_near
#print axioms weightedSum_accepts
#print axioms image_wdot_box
#print axioms remainder_composition
#print axioms complexWeightedSum_master
#print axioms complexWeightedSum_sound
#print axioms complexWeightedSum_invalid_iff
#print axioms complexWeightedSum_ends
#print axioms complexWeightedSum_near
#print axioms complexWeightedSum_accepts
#print axioms complex_composition

end Library.Numerics.LinearAlgebra.Interval.Contraction
