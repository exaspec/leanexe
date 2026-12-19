module

public import Library.Numerics.Poisson.Learned.Field
public import Library.Numerics.Poisson.Comparison.Proof

@[expose] public section

/-!
The proof that the Lean function `learnedPoisson` meets `LearnedCall`, and so `LearnedSpec`.
`shapeOk_iff` and `entriesOk_iff` state the two input checks as the clauses of `ValidLearned`.
`enclosures_fail` and `enclosures_ok` give the program's arrays in the two cases of `Fails`, and
`derived_facts` proves, when no step fails, that they are finite, ordered, and enclose the forcing
and the prediction in the sense of the comparison checker's `Enclosures`: the forcing's jets on the
closed cells by the lift's `forcingJet_spec`, and the prediction by `output_fieldJets` on the odd
cells, which are the closed cells `[j/m, (j+1)/m]`, and on the even cells, which are the nodes.
The comparison checker's `poissonCompare_sound` then gives `CompareSpec` of the report, whose
clauses give each clause of `LearnedSpec` and `LearnedCall`.
-/

namespace Library.Numerics.Poisson.Learned

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval (Contains Encloses finite_iff le_iff_value)
open Library.Numerics.Interval.Jets
open Library.Numerics.Integration (node)
open Library.Numerics.Fourier.Layer (cellAt)
open Library.Numerics.LinearAlgebra.Interval (ofNat_toNat)
open Library.Numerics.Poisson (Solves)
open Library.Numerics.Poisson.Comparison (Report val Enclosures RegularOn Comparisons Accepted
  FirstFailure AllConfirmed WordsAccepted CompareSpec poissonCompare poissonCompare_sound
  comparisonFinite_iff ordered_iff zero_le_iff le_zero_iff)

/-! ### The input checks -/

theorem cellCountOk_iff (w : UInt64) : cellCountOk w = true ↔ ∃ k ≤ 8, w.toNat = 2 ^ k := by
  simp only [cellCountOk, Bool.or_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h0 := hne 0 (by norm_num); have h1 := hne 1 (by norm_num)
    have h2 := hne 2 (by norm_num); have h3 := hne 3 (by norm_num)
    have h4 := hne 4 (by norm_num); have h5 := hne 5 (by norm_num)
    have h6 := hne 6 (by norm_num); have h7 := hne 7 (by norm_num)
    have h8 := hne 8 (by norm_num)
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
    omega
  · rintro ⟨k, hk, h⟩
    interval_cases k <;> norm_num at h <;> omega

theorem sampleCountOk_iff (w : UInt64) :
    sampleCountOk w = true ↔ ∃ k, 5 ≤ k ∧ k ≤ 11 ∧ w.toNat = 2 ^ k := by
  simp only [sampleCountOk, Bool.or_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h5 := hne 5 (by norm_num) (by norm_num); have h6 := hne 6 (by norm_num) (by norm_num)
    have h7 := hne 7 (by norm_num) (by norm_num); have h8 := hne 8 (by norm_num) (by norm_num)
    have h9 := hne 9 (by norm_num) (by norm_num); have h10 := hne 10 (by norm_num) (by norm_num)
    have h11 := hne 11 (by norm_num) (by norm_num)
    norm_num at h5 h6 h7 h8 h9 h10 h11
    omega
  · rintro ⟨k, hk5, hk, h⟩
    interval_cases k <;> norm_num at h <;> omega

theorem cells_word {lo : Array Float} (h1 : 1 ≤ lo.size) (hlo : lo.size < 2 ^ 64) :
    (lo.size.toUInt64 - 1).toNat = lo.size - 1 := by
  have := Library.Numerics.Poisson.Comparison.pred_toNat h1 hlo
  rwa [show lo.size.toUInt64 = UInt64.ofNat lo.size from rfl]

/-- The size check states the sizes and counts of `ValidLearned`. -/
theorem shapeOk_iff {P lo up : Array Float} {N : UInt64} (hP : P.size < 2 ^ 64)
    (hlo : lo.size < 2 ^ 64) (hup : up.size < 2 ^ 64) :
    shapeOk P lo up N = true ↔ P.size = 1177 ∧ up.size = lo.size ∧
      (∃ k ≤ 8, lo.size = 2 ^ k + 1) ∧ ∃ k, 5 ≤ k ∧ k ≤ 11 ∧ N.toNat = 2 ^ k := by
  have eP := LeanExe.Dialect.size_toUInt64 P hP
  have elo := LeanExe.Dialect.size_toUInt64 lo hlo
  have eup := LeanExe.Dialect.size_toUInt64 up hup
  by_cases h0 : lo.size = 0
  · have hw : lo.size.toUInt64 = 0 := by rw [h0]; rfl
    have hc : cellCountOk (lo.size.toUInt64 - 1) = false := by rw [hw]; decide
    simp only [shapeOk, hc, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨-, -, ⟨k, -, hk⟩, -⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  · have hm := cells_word (lo := lo) (by omega) hlo
    simp only [shapeOk, Bool.and_eq_true, beq_iff_eq, cellCountOk_iff, sampleCountOk_iff, hm]
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, eP, elo, eup]
    simp only [UInt64.reduceToNat]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨k, hk, h3⟩⟩, h4⟩
      exact ⟨h1, h2, ⟨k, hk, by omega⟩, h4⟩
    · rintro ⟨h1, h2, ⟨k, hk, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨k, hk, by omega⟩⟩, h4⟩

/-- The word check states the finiteness, order, and boundary clauses of `ValidLearned`. -/
theorem entriesOk_iff {P lo up : Array Float} (hP : P.size = 1177) (hup : up.size = lo.size)
    (h2 : 2 ≤ lo.size) (hlo : lo.size < 2 ^ 64) :
    entriesOk P lo up = true ↔ (∀ j < 1177, Finite P[j]!.toBits) ∧
      (∀ i < lo.size, Finite lo[i]!.toBits ∧ Finite up[i]!.toBits ∧ val lo i ≤ val up i) ∧
      val lo 0 ≤ 0 ∧ 0 ≤ val up 0 ∧ val lo (lo.size - 1) ≤ 0 ∧ 0 ≤ val up (lo.size - 1) := by
  have hm := cells_word (lo := lo) (by omega) hlo
  have mP : P.size % 2 ^ 64 = 1177 := by rw [hP]; norm_num
  have mlo : lo.size % 2 ^ 64 = lo.size := Nat.mod_eq_of_lt hlo
  have mup : up.size % 2 ^ 64 = lo.size := by rw [hup, mlo]
  unfold entriesOk
  simp only [Bool.and_eq_true, comparisonFinite_iff, ordered_iff, decide_eq_true_eq, mP, mlo, mup,
    hm, UInt64.toNat_zero]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨fP, flo⟩, fup⟩, ord⟩, a⟩, b⟩, c⟩, d⟩
    have f0 := flo 0 (by omega)
    have f0' := fup 0 (by omega)
    have fm := flo (lo.size - 1) (by omega)
    have fm' := fup (lo.size - 1) (by omega)
    refine ⟨fP, fun i hi => ⟨flo i hi, fup i hi, (le_iff_value (flo i hi) (fup i hi)).mp
      (ord i hi)⟩, (le_zero_iff f0).mp a, (zero_le_iff f0').mp b, (le_zero_iff fm).mp c,
      (zero_le_iff fm').mp d⟩
  · rintro ⟨fP, hw, a, b, c, d⟩
    have f0 := (hw 0 (by omega))
    have fm := (hw (lo.size - 1) (by omega))
    refine ⟨⟨⟨⟨⟨⟨⟨fP, fun i hi => (hw i hi).1⟩, fun i hi => (hw i hi).2.1⟩, fun i hi =>
      (le_iff_value (hw i hi).1 (hw i hi).2.1).mpr (hw i hi).2.2⟩, (le_zero_iff f0.1).mpr a⟩,
      (zero_le_iff f0.2.1).mpr b⟩, (le_zero_iff fm.1).mpr c⟩, (zero_le_iff fm.2.1).mpr d⟩

/-- The two checks together state `ValidLearned`. -/
theorem checks_iff {P lo up : Array Float} {N : UInt64} (hP : P.size < 2 ^ 64)
    (hlo : lo.size < 2 ^ 64) (hup : up.size < 2 ^ 64) :
    (shapeOk P lo up N = true ∧ entriesOk P lo up = true) ↔ ValidLearned P lo up N := by
  rw [shapeOk_iff hP hlo hup]
  constructor
  · rintro ⟨⟨h1, h2, ⟨k, hk, h3⟩, h4⟩, he⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨a, b, c, d, e, f⟩ := (entriesOk_iff h1 h2 (by omega) hlo).mp he
    exact ⟨h1, a, ⟨k, hk, h3⟩, h2, h4, b, c, d, e, f⟩
  · rintro ⟨h1, a, ⟨k, hk, h3⟩, h2, h4, b, c, d, e, f⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact ⟨⟨h1, h2, ⟨k, hk, h3⟩, h4⟩, (entriesOk_iff h1 h2 (by omega) hlo).mpr ⟨a, b, c, d, e, f⟩⟩

/-- Valid input has a count of cells that `CellCount` describes, `lo.size - 1` as a word. -/
theorem cellCount_of_valid {P lo up : Array Float} {N : UInt64} (hlo : lo.size < 2 ^ 64)
    (h : ValidLearned P lo up N) :
    CellCount (lo.size.toUInt64 - 1) ∧ (lo.size.toUInt64 - 1).toNat = lo.size - 1 := by
  obtain ⟨-, -, ⟨k, hk, h3⟩, -⟩ := h
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm := cells_word (lo := lo) (by omega) hlo
  exact ⟨⟨k, hk, by omega⟩, hm⟩

/-! ### The program's arrays -/

/-- The forcing's jets on the closed cells, as the program builds them. -/
def forcingArray (m : UInt64) : Array Jet2 :=
  LeanExe.build m fun j =>
    Library.Numerics.Fourier.Lift.forcingJetWith Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi (meshPoints m)[(2 * j + 1).toNat]!
      (meshPoints m)[(2 * j + 2).toNat]!

theorem forcingArray_get {m : UInt64} (hm : CellCount m) {j : ℕ} (hj : j < m.toNat) :
    (forcingArray m)[j]! = forcingCell m j := by
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  unfold forcingArray
  rw [LeanExe.Dialect.build_get hj]
  have a : (2 * UInt64.ofNat j + 1).toNat = 2 * j + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have b : (2 * UInt64.ofNat j + 2).toNat = 2 * j + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [a, b]
  rfl

/-- After a failed step, the program's arrays are empty with status 1. -/
theorem enclosures_fail {P : Array Float} {N m : UInt64} (hm : CellCount m) (h : Fails P N m) :
    enclosures P N m = ⟨1, #[], #[], #[], #[], #[], #[]⟩ := by
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  unfold enclosures enclosuresWith
  simp only []
  split_ifs with c1 c2 c3 c4 c5 c6 c7
  · exfalso
    simp only [beq_iff_eq] at c1 c2 c3 c4 c5 c6
    rcases h with h | h | h | h | h | h | ⟨j, hj, h⟩
    · exact h c1
    · exact h c2
    · exact h c3
    · exact h c4
    · exact h c5
    · exact h c6
    · have := LeanExe.Dialect.loop_and_iff.mp c7 j hj
      rw [beq_iff_eq, ofNat_toNat (by omega)] at this
      have e := forcingArray_get hm hj
      unfold forcingArray at e
      rw [e] at this
      exact h this
  all_goals rfl

/-- When no step fails, the program's arrays are the forcing's ends on the closed cells and the
output's ends on the closed cells and at the nodes, with status 0. -/
theorem enclosures_ok {P : Array Float} {N m : UInt64} (hm : CellCount m) (h : ¬Fails P N m) :
    enclosures P N m =
      ⟨0, LeanExe.build m fun j => (forcingArray m)[j.toNat]!.val.lo,
        LeanExe.build m fun j => (forcingArray m)[j.toNat]!.val.hi,
        LeanExe.build m fun j => (outputStep P N m).d2lo[(2 * j + 1).toNat]!,
        LeanExe.build m fun j => (outputStep P N m).d2hi[(2 * j + 1).toNat]!,
        LeanExe.build (m + 1) fun i => (outputStep P N m).vlo[(2 * i).toNat]!,
        LeanExe.build (m + 1) fun i => (outputStep P N m).vhi[(2 * i).toNat]!⟩ := by
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  simp only [Fails, not_or, not_exists, not_and, not_not] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  unfold enclosures enclosuresWith
  simp only []
  split_ifs with d1 d2 d3 d4 d5 d6 d7
  · rfl
  all_goals exfalso
  all_goals first
    | exact d1 (by rw [beq_iff_eq]; exact c1)
    | exact d2 (by rw [beq_iff_eq]; exact c2)
    | exact d3 (by rw [beq_iff_eq]; exact c3)
    | exact d4 (by rw [beq_iff_eq]; exact c4)
    | exact d5 (by rw [beq_iff_eq]; exact c5)
    | exact d6 (by rw [beq_iff_eq]; exact c6)
    | (apply d7
       refine LeanExe.Dialect.loop_and_iff.mpr fun j hj => ?_
       rw [beq_iff_eq, ofNat_toNat (by omega)]
       have e := forcingArray_get hm hj
       unfold forcingArray at e
       rw [e]
       exact c7 j hj)

theorem enclosures_status {P : Array Float} {N m : UInt64} (hm : CellCount m) :
    (enclosures P N m).status = 0 ↔ ¬Fails P N m := by
  constructor
  · intro hs hf
    rw [enclosures_fail hm hf] at hs
    exact absurd hs (by decide)
  · intro hf
    rw [enclosures_ok hm hf]

/-! ### The arrays enclose the forcing and the prediction -/

/-- A function that a jet encloses on a closed cell is continuous on the cell and twice
differentiable inside it. -/
theorem regularOn_of_jetOn {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} (h : JetOn J a b f) :
    RegularOn a b f := by
  obtain ⟨f₁, f₂, hf⟩ := h
  refine ⟨fun x hx => ((hf x hx).1.self_of_nhds).continuousAt.continuousWithinAt,
    fun x hx => ((hf x (Ioo_subset_Icc_self hx)).1.self_of_nhds).differentiableAt
      |>.differentiableWithinAt, fun x hx => ?_⟩
  obtain ⟨d, d2, -⟩ := hf x (Ioo_subset_Icc_self hx)
  have hev : deriv f =ᶠ[nhds x] f₁ := by
    filter_upwards [d] with y hy
    exact hy.deriv
  exact (d2.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

theorem half_index (j c : ℕ) (hc : c < 2) : (2 * j + c) / 2 = j := by omega

/-- When no step fails, the program's arrays have status 0, finite ends in order, and enclose the
forcing on the cells, the prediction's second derivative inside them with the prediction regular
on each closed cell, and the prediction at the nodes. -/
theorem derived_facts {P : Array Float} {N m : UInt64} (hm : CellCount m) (hP : P.size < 2 ^ 63)
    (h : ¬Fails P N m) :
    (enclosures P N m).status = 0 ∧
    (∀ j < m.toNat, Finite (enclosures P N m).aLo[j]!.toBits ∧
      Finite (enclosures P N m).aHi[j]!.toBits ∧ Finite (enclosures P N m).dLo[j]!.toBits ∧
      Finite (enclosures P N m).dHi[j]!.toBits ∧
      val (enclosures P N m).aLo j ≤ val (enclosures P N m).aHi j ∧
      val (enclosures P N m).dLo j ≤ val (enclosures P N m).dHi j) ∧
    (∀ i ≤ m.toNat, Finite (enclosures P N m).vLo[i]!.toBits ∧
      Finite (enclosures P N m).vHi[i]!.toBits ∧
      val (enclosures P N m).vLo i ≤ val (enclosures P N m).vHi i) ∧
    Encloses6 P m.toNat (enclosures P N m).aLo (enclosures P N m).aHi (enclosures P N m).dLo
      (enclosures P N m).dHi (enclosures P N m).vLo (enclosures P N m).vHi := by
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  have hs : (enclosures P N m).status = 0 := (enclosures_status hm).mpr h
  have hsteps := h
  simp only [Fails, not_or, not_exists, not_and, not_not] at hsteps
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hsteps
  have hout := output_fieldJets hm hP c1 c2 c3 c4 c5 c6
  refine ⟨hs, ?_⟩
  rw [enclosures_ok hm h]
  dsimp only
  set V := outputStep P N m with hVdef
  set xs := meshPoints m with hxs
  have hm1 : (m + 1).toNat = m.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have hmpos : (0 : ℝ) < m.toNat := by exact_mod_cast h1
  have word2 : ∀ j ≤ m.toNat, ∀ c < 2, (2 * UInt64.ofNat j + UInt64.ofNat c).toNat = 2 * j + c := by
    intro j hj c hc
    rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat (by omega), ofNat_toNat (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have eA : ∀ j < m.toNat, (LeanExe.build m fun j => (forcingArray m)[j.toNat]!.val.lo)[j]! =
      (forcingCell m j).val.lo := fun j hj => by
    rw [LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), forcingArray_get hm hj]
  have eA' : ∀ j < m.toNat, (LeanExe.build m fun j => (forcingArray m)[j.toNat]!.val.hi)[j]! =
      (forcingCell m j).val.hi := fun j hj => by
    rw [LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), forcingArray_get hm hj]
  have eD : ∀ j < m.toNat, (LeanExe.build m fun j => V.d2lo[(2 * j + 1).toNat]!)[j]! =
      V.d2lo[2 * j + 1]! := fun j hj => by
    rw [LeanExe.Dialect.build_get hj]
    have := word2 j hj.le 1 (by omega)
    rw [UInt64.ofNat_one] at this
    rw [this]
  have eD' : ∀ j < m.toNat, (LeanExe.build m fun j => V.d2hi[(2 * j + 1).toNat]!)[j]! =
      V.d2hi[2 * j + 1]! := fun j hj => by
    rw [LeanExe.Dialect.build_get hj]
    have := word2 j hj.le 1 (by omega)
    rw [UInt64.ofNat_one] at this
    rw [this]
  have eV : ∀ i ≤ m.toNat, (LeanExe.build (m + 1) fun i => V.vlo[(2 * i).toNat]!)[i]! =
      V.vlo[2 * i]! := fun i hi => by
    rw [LeanExe.Dialect.build_get (by rw [hm1]; omega)]
    have : (2 * UInt64.ofNat i).toNat = 2 * i := by
      rw [UInt64.toNat_mul, ofNat_toNat (by omega)]
      simp only [UInt64.reduceToNat]
      omega
    rw [this]
  have eV' : ∀ i ≤ m.toNat, (LeanExe.build (m + 1) fun i => V.vhi[(2 * i).toNat]!)[i]! =
      V.vhi[2 * i]! := fun i hi => by
    rw [LeanExe.Dialect.build_get (by rw [hm1]; omega)]
    have : (2 * UInt64.ofNat i).toNat = 2 * i := by
      rw [UInt64.toNat_mul, ofNat_toNat (by omega)]
      simp only [UInt64.reduceToNat]
      omega
    rw [this]
  have nodeE : ∀ k < 2 * m.toNat + 2, node xs k = ((k / 2 : ℕ) : ℝ) / (m.toNat : ℝ) :=
    fun k hk => mesh_node hm hk
  have nOdd : ∀ j < m.toNat, node xs (2 * j + 1) = (j : ℝ) / m.toNat ∧
      node xs (2 * j + 1 + 1) = ((j : ℝ) + 1) / m.toNat := fun j hj => by
    rw [nodeE _ (by omega), nodeE _ (by omega), half_index j 1 (by omega),
      show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    push_cast
    exact ⟨rfl, rfl⟩
  have nEven : ∀ i ≤ m.toNat, node xs (2 * i) = (i : ℝ) / m.toNat ∧
      node xs (2 * i + 1) = (i : ℝ) / m.toNat := fun i hi => by
    rw [nodeE _ (by omega), nodeE _ (by omega), show 2 * i / 2 = i by omega,
      half_index i 1 (by omega)]
    exact ⟨rfl, rfl⟩
  -- the forcing's intervals on the closed cells
  have hF : ∀ j < m.toNat, ∀ x ∈ Icc ((j : ℝ) / m.toNat) (((j : ℝ) + 1) / m.toNat),
      Contains (forcingCell m j).val (forcing x) := by
    intro j hj x hx
    obtain ⟨-, -, -, henc, -⟩ := Library.Numerics.Fourier.Lift.forcingJet_spec xs[2 * j + 1]!
      xs[2 * j + 2]!
    obtain ⟨na, nb⟩ := nOdd j hj
    have ha : value xs[2 * j + 1]!.toBits = (j : ℝ) / m.toNat := na
    have hb : value xs[2 * j + 2]!.toBits = ((j : ℝ) + 1) / m.toNat := nb
    rw [ha, hb] at henc
    rw [forcing_eq_lift]
    exact (henc x hx).1 (c7 j hj)
  -- the output's intervals
  have hOdd : ∀ j < m.toNat, JetOn (cellAt V.vlo V.vhi V.d1lo V.d1hi V.d2lo V.d2hi (2 * j + 1))
      ((j : ℝ) / m.toNat) (((j : ℝ) + 1) / m.toNat) (prediction P) := fun j hj => by
    have := hout (2 * j + 1) (by omega)
    rwa [(nOdd j hj).1, (nOdd j hj).2] at this
  have hEven : ∀ i ≤ m.toNat, JetOn (cellAt V.vlo V.vhi V.d1lo V.d1hi V.d2lo V.d2hi (2 * i))
      ((i : ℝ) / m.toNat) ((i : ℝ) / m.toNat) (prediction P) := fun i hi => by
    have := hout (2 * i) (by omega)
    rwa [(nEven i hi).1, (nEven i hi).2] at this
  have hmid : ∀ j < m.toNat, ((j : ℝ) + 1 / 2) / m.toNat ∈
      Icc ((j : ℝ) / m.toNat) (((j : ℝ) + 1) / m.toNat) := fun j _ =>
    ⟨div_le_div_of_nonneg_right (by linarith) hmpos.le,
      div_le_div_of_nonneg_right (by linarith) hmpos.le⟩
  have hnode : ∀ i ≤ m.toNat, (i : ℝ) / m.toNat ∈ Icc ((i : ℝ) / m.toNat) ((i : ℝ) / m.toNat) :=
    fun i _ => ⟨le_rfl, le_rfl⟩
  have hsA : (LeanExe.build m fun j => (forcingArray m)[j.toNat]!.val.lo).size = m.toNat :=
    LeanExe.Dialect.build_size _ _
  refine ⟨fun j hj => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨-, fa, fb, la, lb⟩ := hF j hj _ (hmid j hj)
    obtain ⟨-, fc, fd, lc, ld⟩ := (hOdd j hj).deriv2_mem (hmid j hj)
    unfold val
    rw [eA j hj, eA' j hj, eD j hj, eD' j hj]
    exact ⟨fa, fb, fc, fd, la.trans lb, lc.trans ld⟩
  · obtain ⟨f₁, f₂, hf⟩ := hEven i hi
    obtain ⟨-, fa, fb, la, lb⟩ := (hf _ (hnode i hi)).2.2.1
    unfold val
    rw [eV i hi, eV' i hi]
    exact ⟨fa, fb, la.trans lb⟩
  · refine ⟨LeanExe.Dialect.build_size _ _, LeanExe.Dialect.build_size _ _,
      LeanExe.Dialect.build_size _ _, LeanExe.Dialect.build_size _ _,
      by rw [LeanExe.Dialect.build_size, hm1], by rw [LeanExe.Dialect.build_size, hm1], ?_⟩
    refine ⟨fun j hj x hx => ?_, fun j hj => ?_, fun j hj x hx => ?_, fun i hi => ?_⟩
    · rw [hsA] at hj hx
      obtain ⟨-, -, -, la, lb⟩ := hF j hj x (Ioo_subset_Icc_self hx)
      unfold val
      rw [eA j hj, eA' j hj]
      exact ⟨la, lb⟩
    · rw [hsA] at hj ⊢
      exact regularOn_of_jetOn (hOdd j hj)
    · rw [hsA] at hj hx
      obtain ⟨-, -, -, la, lb⟩ := (hOdd j hj).deriv2_mem (Ioo_subset_Icc_self hx)
      unfold val
      rw [eD j hj, eD' j hj]
      exact ⟨la, lb⟩
    · rw [hsA] at hi ⊢
      obtain ⟨f₁, f₂, hf⟩ := hEven i hi
      obtain ⟨-, -, -, la, lb⟩ := (hf _ (hnode i hi)).2.2.1
      unfold val
      rw [eV i hi, eV' i hi]
      exact ⟨la, lb⟩

/-! ### The relation of the call -/

/-- With valid input and no failed step, the program's arrays and the proposals are valid input of
the comparison checker. -/
theorem compare_valid {P lo up : Array Float} {N : UInt64} (hP : P.size < 2 ^ 63)
    (hlo : lo.size < 2 ^ 63) (hv : ValidLearned P lo up N)
    (hf : ¬Fails P N (lo.size.toUInt64 - 1)) :
    Library.Numerics.Poisson.Comparison.Valid (enclosures P N (lo.size.toUInt64 - 1)).aLo
      (enclosures P N (lo.size.toUInt64 - 1)).aHi (enclosures P N (lo.size.toUInt64 - 1)).dLo
      (enclosures P N (lo.size.toUInt64 - 1)).dHi (enclosures P N (lo.size.toUInt64 - 1)).vLo
      (enclosures P N (lo.size.toUInt64 - 1)).vHi lo up := by
  obtain ⟨hcc, hmw⟩ := cellCount_of_valid (by omega) hv
  obtain ⟨h1, h256⟩ := cellCount_pos hcc
  obtain ⟨-, hfa, hfv, sa, sb, sc, sd, se, sf, -⟩ := derived_facts hcc hP hf
  obtain ⟨-, -, -, hup, -, hw, b1, b2, b3, b4⟩ := hv
  rw [hmw] at sa sb sc sd se sf hfa hfv
  unfold Library.Numerics.Poisson.Comparison.Valid
  rw [sa]
  refine ⟨by omega, by omega, sb, sc, sd, se, sf, by omega,
    by omega, hfa, fun i hi => ?_, b1, b2, b3, b4⟩
  obtain ⟨f1, f2, f3⟩ := hfv i hi
  obtain ⟨g1, g2, g3⟩ := hw i (by omega)
  exact ⟨f1, f2, g1, g2, f3, g3⟩

/-- **The Lean function meets the call relation.**  For vectors of fewer than `2^63` words. -/
theorem learnedPoisson_exact (P lo up : Array Float) (N : UInt64) (hP : P.size < 2 ^ 63)
    (hlo : lo.size < 2 ^ 63) (hup : up.size < 2 ^ 63) :
    LearnedCall P lo up N (learnedPoisson P lo up N) := by
  have hchk := checks_iff (P := P) (lo := lo) (up := up) (N := N) (by omega) (by omega) (by omega)
  simp only [LearnedCall]
  by_cases hv : ValidLearned P lo up N
  swap
  · have hr : learnedPoisson P lo up N = ⟨1, 0, 0.0, 0.0, 0.0⟩ := by
      unfold learnedPoisson learnedPoissonWith
      by_cases hs : shapeOk P lo up N = true
      · have he : ¬entriesOk P lo up = true := fun he => hv (hchk.mp ⟨hs, he⟩)
        rw [ite_eq_left hs, ite_eq_right he]
      · rw [ite_eq_right hs]
    rw [hr]
    refine ⟨⟨Or.inr (Or.inl rfl), ⟨fun _ => hv, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hv⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hv⟩,
      ⟨fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd h.1 hv⟩,
      fun h => absurd h hv, fun h => absurd h hv, fun h => absurd h hv⟩
  obtain ⟨hcc, hmw⟩ := cellCount_of_valid (by omega) hv
  obtain ⟨h1, h256⟩ := cellCount_pos hcc
  have hprog : learnedPoisson P lo up N =
      if (enclosures P N (lo.size.toUInt64 - 1)).status == 0 then
        poissonCompare (enclosures P N (lo.size.toUInt64 - 1)).aLo
          (enclosures P N (lo.size.toUInt64 - 1)).aHi (enclosures P N (lo.size.toUInt64 - 1)).dLo
          (enclosures P N (lo.size.toUInt64 - 1)).dHi (enclosures P N (lo.size.toUInt64 - 1)).vLo
          (enclosures P N (lo.size.toUInt64 - 1)).vHi lo up
      else ⟨3, 0, 0.0, 0.0, 0.0⟩ := by
    obtain ⟨hs, he⟩ := hchk.mpr hv
    unfold learnedPoisson learnedPoissonWith
    rw [ite_eq_left hs, ite_eq_left he]
    rfl
  by_cases hf : Fails P N (lo.size.toUInt64 - 1)
  · have hr : learnedPoisson P lo up N = ⟨3, 0, 0.0, 0.0, 0.0⟩ := by
      rw [hprog, enclosures_fail hcc hf]
      rfl
    rw [hr]
    refine ⟨⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨fun h => absurd h (by decide),
      fun h => absurd hv h⟩, fun _ => ⟨rfl, rfl, rfl⟩,
      fun h => by rcases h with h | h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun _ => Or.inl rfl,
      fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨hv, Or.inl hf⟩, fun _ => rfl⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd hf h.2.1⟩,
      ⟨fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd hf h.2.1⟩,
      fun _ _ => rfl, fun _ h => absurd hf h, fun _ h => absurd hf h⟩
  obtain ⟨hs0, hfa, hfv, henc⟩ := derived_facts hcc hP hf
  have hr : learnedPoisson P lo up N =
      poissonCompare (enclosures P N (lo.size.toUInt64 - 1)).aLo
        (enclosures P N (lo.size.toUInt64 - 1)).aHi (enclosures P N (lo.size.toUInt64 - 1)).dLo
        (enclosures P N (lo.size.toUInt64 - 1)).dHi (enclosures P N (lo.size.toUInt64 - 1)).vLo
        (enclosures P N (lo.size.toUInt64 - 1)).vHi lo up := by
    rw [hprog, hs0]
    rfl
  rw [hmw] at hfa hfv henc
  have hValid := compare_valid hP hlo hv hf
  obtain ⟨sa, sb, sc, sd, se, sf, enc⟩ := henc
  have cs := poissonCompare_sound (aLo := (enclosures P N (lo.size.toUInt64 - 1)).aLo)
    (aHi := (enclosures P N (lo.size.toUInt64 - 1)).aHi)
    (dLo := (enclosures P N (lo.size.toUInt64 - 1)).dLo)
    (dHi := (enclosures P N (lo.size.toUInt64 - 1)).dHi)
    (vLo := (enclosures P N (lo.size.toUInt64 - 1)).vLo)
    (vHi := (enclosures P N (lo.size.toUInt64 - 1)).vHi) (lo := lo) (up := up)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [← hr] at cs
  have cs' := cs
  obtain ⟨c1, c2, c4, c3, c02, cnode, cnode0, czero, ccert, c0, c2'⟩ := cs'
  set d := enclosures P N (lo.size.toUInt64 - 1) with hd
  set r := learnedPoisson P lo up N with hrdef
  have henc6 : Encloses6 P (lo.size - 1) d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi :=
    ⟨sa, sb, sc, sd, se, sf, enc⟩
  have hn1 : r.status ≠ 1 := fun h => (c2.mp h) hValid
  refine ⟨⟨c1, ⟨fun h => absurd h hn1, fun h => absurd hv h⟩, czero, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, c0, c2'⟩, ⟨fun h => ⟨hv, Or.inr ⟨hf, (c3.mp h).2⟩⟩,
    fun h => c3.mpr ⟨hValid, h.2.elim (fun h' => absurd h' hf) (fun h' => h'.2)⟩⟩,
    ⟨fun h => ⟨hv, hf, (c4.mp h).2⟩, fun h => c4.mpr ⟨hValid, h.2.2⟩⟩,
    ⟨fun h => ⟨hv, hf, (c02.mp h).2⟩, fun h => c02.mpr ⟨hValid, h.2.2⟩⟩,
    fun _ h => absurd h hf, fun _ _ k hk => cnode hValid k hk, fun _ _ => ⟨hs0, henc6, hr, cs⟩⟩
  · -- status 0, 1, or 2: node 0
    rcases h with h | h | h
    · exact cnode0 (Or.inr (c02.mp (Or.inl h)).2.1)
    · exact absurd h hn1
    · exact cnode0 (Or.inr (c02.mp (Or.inr h)).2.1)
  · -- status 4: the first failing node
    obtain ⟨-, k, hk, hacc⟩ := c4.mp h
    have hnk := cnode hValid k hk
    refine ⟨d.aLo, d.aHi, d.dLo, d.dHi, d.vLo, d.vHi, henc6, ?_, ?_⟩ <;> rw [hnk]
    exacts [hk, hacc]
  · -- status 3: node 0 or the first failing node with a rejected interval
    obtain ⟨-, hk | hw⟩ := c3.mp h
    · obtain ⟨k, hk, hacc⟩ := hk
      have hnk := cnode hValid k hk
      refine Or.inr ⟨d.aLo, d.aHi, d.dLo, d.dHi, d.vLo, d.vHi, henc6, ?_, ?_⟩ <;> rw [hnk]
      exacts [hk, hacc]
    · exact Or.inl (cnode0 (Or.inr hw.1))
  · -- status 0 or 2: the certificate
    obtain ⟨fB, fE, fR, -, -, -, cmp, hE, hR, hEB, cert⟩ := ccert h
    unfold Library.Numerics.Poisson.Comparison.Certified at cert
    rw [sa] at hE hR hEB cert
    have hm0 : 0 < lo.size - 1 := by omega
    obtain ⟨-, -, -, -, -, hw, -⟩ := hv
    have hE0 := hE 0 (by omega)
    have hR0 := hR 0 hm0
    have hlu := (hw 0 (by omega)).2.2
    have hvv := (hfv 0 (by omega)).2.2
    obtain ⟨-, -, -, -, haa, hdd⟩ := hfa 0 hm0
    have hEn : 0 ≤ value r.nodal.toBits := by linarith [hE0.1, hE0.2]
    have hRn : 0 ≤ value r.residual.toBits := by linarith [hR0.1, hR0.2]
    have hBn : 0 ≤ value r.bound.toBits := by
      have : 0 ≤ value r.residual.toBits / (8 * ((lo.size - 1 : ℕ) : ℝ) ^ 2) := by positivity
      linarith
    refine ⟨fB, fE, fR, hEn, hRn, hBn, hEB, ⟨d.aLo, d.aHi, d.dLo, d.dHi, d.vLo, d.vHi, henc6, cmp,
      hE, hR⟩, fun u hu => ?_⟩
    have := cert forcing u (prediction P) enc hu
    exact this

end Library.Numerics.Poisson.Learned
