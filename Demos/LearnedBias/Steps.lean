module

public import Library.Numerics.Poisson.Learned.Spec
public import LeanExe.Dialect.Lemmas
public import Demos.LearnedBias.Agree

@[expose] public section

/-!
The steps of the learned Poisson checker before its output layer, as functions of the parameter
array.  Each step reads the array only through its size and the words below a bound, for every `N`
and `m`.  The coefficients and the lift read the size, in the lift's input check `paramsOk`, and
the words below 52, the Fourier step adds the words below 1128, and the fifth and sixth steps add
the words below 1168.  The prefix lemmas state this as equalities of whole results, status
included, and `coefficients_eq` to `sixthStep_eq` specialize them to pairs of `SameBelowLast`.
`outputStep_sameBelowLast` writes the output step of `Q` over the sixth step of `P`.

The proofs work up from the reads.  `LeanExe.Dialect.build_congr` and `LeanExe.Dialect.loop_congr`
turn a read `P[e]!` under a build or a loop into a bound on `e`, and the congruences of
`paramsOk`, `liftJetWith`, `nodeVal`, `liftCoeffsWith`, `liftedField`, and `fourierField` are
equations of functions, so that `rw` replaces them under the programs' `let`s and binders.  A
cell's channel `k / n` lies below `cout` for every `k` below the word `cout * n`, wrapped or not
(`div_lt_of_lt_mul`).
-/

namespace LearnedBias

open Library.Numerics.Fourier.Lift (paramsOk liftJetWith nodeVal m2I channelCoeffs liftCoeffsWith)
open Library.Numerics.Fourier.Fno (affineCell spectralCell)
open Library.Numerics.Interval.Jets (collectJets jetAdd)
open Library.Numerics.Poisson.Learned (coefficients lifted fourierStep fifthStep sixthStep
  outputStep liftedField fourierField affineLayer)

/-- Closes a bound on a word index from bounds on its parts: the sums and products of the index
read as numbers with remainders by `2^64`, which `Nat.mod_eq_of_lt` removes from the inside out with
`omega` as the discharger. -/
local macro "word_index_bound" : tactic =>
  `(tactic| (
    try simp only [UInt64.reduceAdd, UInt64.reduceMul, UInt64.reduceToNat] at *
    try simp (disch := omega) only [UInt64.reduceAdd, UInt64.reduceMul, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_eq_of_lt]
    omega))

private theorem ofNat_toNat {k : ℕ} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

/-- The channel `k / n` of an entry `k` below the word `cout * n` lies below `cout`. -/
theorem div_lt_of_lt_mul {k n cout : UInt64} (hk : k.toNat < (cout * n).toNat) :
    (k / n).toNat < cout.toNat := by
  rw [UInt64.toNat_div]
  rw [UInt64.toNat_mul] at hk
  rcases Nat.eq_zero_or_pos n.toNat with h0 | hpos
  · rw [h0] at hk
    simp at hk
  · exact (Nat.div_lt_iff_lt_mul hpos).mpr (lt_of_lt_of_le hk (Nat.mod_le _ _))

/-! ### The lift -/

theorem paramsOk_congr {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) : paramsOk P = paramsOk Q := by
  unfold paramsOk
  rw [hs]
  congr 1
  apply LeanExe.Dialect.loop_congr
  intro k hk s
  have hk' : k < 52 := by simpa using hk
  simp only [ofNat_toNat (show k < 2 ^ 64 by omega), h k hk']

theorem liftJetWith_congr {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (inv half : Array UInt64) :
    liftJetWith inv half P = liftJetWith inv half Q := by
  funext a b
  have e1 : (LeanExe.build 8 fun i => P[i.toNat]!) = LeanExe.build 8 fun i => Q[i.toNat]! :=
    LeanExe.Dialect.build_congr fun i hi => h _ (by word_index_bound)
  have e2 : (LeanExe.build 8 fun i => P[(i + 8).toNat]!) =
      LeanExe.build 8 fun i => Q[(i + 8).toNat]! :=
    LeanExe.Dialect.build_congr fun i hi => h _ (by word_index_bound)
  have e3 : (LeanExe.build 32 fun i => P[(i + 16).toNat]!) =
      LeanExe.build 32 fun i => Q[(i + 16).toNat]! :=
    LeanExe.Dialect.build_congr fun i hi => h _ (by word_index_bound)
  have e4 : (LeanExe.build 4 fun i => P[(i + 48).toNat]!) =
      LeanExe.build 4 fun i => Q[(i + 48).toNat]! :=
    LeanExe.Dialect.build_congr fun i hi => h _ (by word_index_bound)
  unfold liftJetWith
  rw [paramsOk_congr hs h, e1, e2, e3, e4]

theorem nodeVal_congr {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (inv half : Array UInt64) :
    nodeVal inv half P = nodeVal inv half Q := by
  funext N j
  unfold nodeVal
  rw [liftJetWith_congr hs h]

theorem m2I_congr {P Q : Array Float} (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) {c : UInt64}
    (hc : c.toNat < 4) : m2I P c = m2I Q c := by
  unfold m2I
  apply LeanExe.Dialect.loop_congr
  intro k hk s
  have hk' : k < 8 := by simpa using hk
  have e : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have i2 : (16 + 8 * c + UInt64.ofNat k).toNat = 16 + 8 * c.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, e]
    simp only [UInt64.reduceToNat]
    omega
  simp only [e, i2, h k (by omega), h (16 + 8 * c.toNat + k) (by omega)]

theorem channelCoeffs_congr {P Q : Array Float} (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!)
    {c : UInt64} (hc : c.toNat < 4) (inv half : Array UInt64)
    (vals : Array Library.Numerics.Fourier.Lift.NodeVal) (N : UInt64) :
    channelCoeffs inv half P vals N c = channelCoeffs inv half Q vals N c := by
  unfold channelCoeffs
  rw [m2I_congr h hc]

theorem liftCoeffsWith_congr {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (inv half : Array UInt64) :
    liftCoeffsWith inv half P = liftCoeffsWith inv half Q := by
  funext N
  unfold liftCoeffsWith
  rw [paramsOk_congr hs h, nodeVal_congr hs h]
  simp only [channelCoeffs_congr h (c := 0) (by decide) inv half,
    channelCoeffs_congr h (c := 1) (by decide) inv half,
    channelCoeffs_congr h (c := 2) (by decide) inv half,
    channelCoeffs_congr h (c := 3) (by decide) inv half]

theorem liftedField_congr {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (inv half : Array UInt64) :
    liftedField inv half P = liftedField inv half Q := by
  funext xs n
  unfold liftedField
  rw [liftJetWith_congr hs h]

/-! ### The cells of the network -/

/-- An affine cell reads its row of weights and its bias. -/
theorem affineCell_congr {P Q : Array Float} {off cin cout c : UInt64}
    {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n i : UInt64}
    (hw : ∀ j : UInt64, j.toNat < cin.toNat →
      P[(off + c * cin + j).toNat]! = Q[(off + c * cin + j).toNat]!)
    (hb : P[(off + cout * cin + c).toNat]! = Q[(off + cout * cin + c).toNat]!) :
    affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i =
      affineCell Q off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i := by
  unfold affineCell
  rw [LeanExe.Dialect.build_congr hw, hb]

/-- A spectral cell reads the real and imaginary parts of its multipliers. -/
theorem spectralCell_congr {P Q : Array Float} {offR cin cout K c : UInt64}
    {inv half : Array UInt64} {xs : Array Float} {L : Float} {relo rehi imlo imhi : Array Float}
    {i : UInt64}
    (hr : ∀ j : UInt64, j.toNat < cin.toNat → ∀ k : UInt64, k.toNat < (2 * K + 1).toNat →
      P[(offR + (c * cin + j) * (2 * K + 1) + k).toNat]! =
          Q[(offR + (c * cin + j) * (2 * K + 1) + k).toNat]! ∧
        P[(offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + k).toNat]! =
          Q[(offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + k).toNat]!) :
    spectralCell inv half xs L P offR cin cout K relo rehi imlo imhi c i =
      spectralCell inv half xs L Q offR cin cout K relo rehi imlo imhi c i := by
  unfold spectralCell
  apply LeanExe.Dialect.loop_congr
  intro j hj s
  have hj' : (UInt64.ofNat j).toNat < cin.toNat := by
    rw [ofNat_toNat (lt_of_lt_of_le hj (UInt64.toNat_lt cin).le)]
    exact hj
  dsimp only
  rw [LeanExe.Dialect.build_congr fun k hk => (hr _ hj' k hk).1,
    LeanExe.Dialect.build_congr fun k hk => (hr _ hj' k hk).2]

/-- The Fourier layer of the checker reads the words below 1128. -/
theorem fourierField_congr {P Q : Array Float} (h : ∀ i : ℕ, i < 1128 → P[i]! = Q[i]!)
    (inv half : Array UInt64) (xs : Array Float) :
    fourierField inv half xs P = fourierField inv half xs Q := by
  funext relo rehi imlo imhi vlo vhi d1lo d1hi d2lo d2hi n
  unfold fourierField
  refine congrArg (fun R => collectJets R (4 * n)) (LeanExe.Dialect.build_congr fun k hk => ?_)
  have hc := div_lt_of_lt_mul hk
  exact congrArg₂ jetAdd
    (affineCell_congr (fun j hj => h _ (by word_index_bound)) (h _ (by word_index_bound)))
    (spectralCell_congr fun j hj t ht => ⟨h _ (by word_index_bound), h _ (by word_index_bound)⟩)

/-- The fifth layer of the checker, the affine map from 4 to 8 channels at 1128, reads the words
below 1168. -/
theorem affineLayer_fifth_congr {P Q : Array Float} (h : ∀ i : ℕ, i < 1168 → P[i]! = Q[i]!) :
    affineLayer P 1128 4 8 = affineLayer Q 1128 4 8 := by
  funext vlo vhi d1lo d1hi d2lo d2hi n
  unfold affineLayer
  refine congrArg (fun R => collectJets R (8 * n)) (LeanExe.Dialect.build_congr fun k hk => ?_)
  have hc := div_lt_of_lt_mul hk
  exact affineCell_congr (fun j hj => h _ (by word_index_bound)) (h _ (by word_index_bound))

/-! ### The steps -/

/-- The coefficients read the size and the words below 52, for every `N`. -/
theorem coefficients_prefix {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (N : UInt64) :
    coefficients Q N = coefficients P N := by
  unfold coefficients
  rw [liftCoeffsWith_congr hs h]

/-- The lifted field reads the size and the words below 52, for every `m`. -/
theorem lifted_prefix {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 52 → P[i]! = Q[i]!) (m : UInt64) :
    lifted Q m = lifted P m := by
  unfold lifted
  rw [liftedField_congr hs h]

/-- The Fourier step reads the size and the words below 1128, for every `N` and `m`. -/
theorem fourierStep_prefix {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 1128 → P[i]! = Q[i]!) (N m : UInt64) :
    fourierStep Q N m = fourierStep P N m := by
  have h52 : ∀ i : ℕ, i < 52 → P[i]! = Q[i]! := fun i hi => h i (by omega)
  unfold fourierStep
  rw [coefficients_prefix hs h52 N, lifted_prefix hs h52 m, fourierField_congr h]

/-- The fifth step reads the size and the words below 1168, for every `N` and `m`. -/
theorem fifthStep_prefix {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 1168 → P[i]! = Q[i]!) (N m : UInt64) :
    fifthStep Q N m = fifthStep P N m := by
  unfold fifthStep
  rw [fourierStep_prefix hs (fun i hi => h i (by omega)) N m, affineLayer_fifth_congr h]

/-- The sixth step reads the size and the words below 1168, for every `N` and `m`. -/
theorem sixthStep_prefix {P Q : Array Float} (hs : P.size = Q.size)
    (h : ∀ i : ℕ, i < 1168 → P[i]! = Q[i]!) (N m : UInt64) :
    sixthStep Q N m = sixthStep P N m := by
  unfold sixthStep
  rw [fifthStep_prefix hs h N m]

/-! ### Pairs that differ in the last word -/

theorem SameBelowLast.prefix {P Q : Array Float} (h : SameBelowLast P Q) {B : ℕ} (hB : B ≤ 1176) :
    ∀ i : ℕ, i < B → P[i]! = Q[i]! :=
  fun _ hi => h.get_eq (by omega)

theorem coefficients_eq {P Q : Array Float} (h : SameBelowLast P Q) (N : UInt64) :
    coefficients Q N = coefficients P N :=
  coefficients_prefix h.size_eq (h.prefix (by decide)) N

theorem lifted_eq {P Q : Array Float} (h : SameBelowLast P Q) (m : UInt64) :
    lifted Q m = lifted P m :=
  lifted_prefix h.size_eq (h.prefix (by decide)) m

theorem fourierStep_eq {P Q : Array Float} (h : SameBelowLast P Q) (N m : UInt64) :
    fourierStep Q N m = fourierStep P N m :=
  fourierStep_prefix h.size_eq (h.prefix (by decide)) N m

theorem fifthStep_eq {P Q : Array Float} (h : SameBelowLast P Q) (N m : UInt64) :
    fifthStep Q N m = fifthStep P N m :=
  fifthStep_prefix h.size_eq (h.prefix (by decide)) N m

theorem sixthStep_eq {P Q : Array Float} (h : SameBelowLast P Q) (N m : UInt64) :
    sixthStep Q N m = sixthStep P N m :=
  sixthStep_prefix h.size_eq (h.prefix (by decide)) N m

/-- The output step of `Q` is the output layer of `Q` on the sixth step of `P`.  The output layer
reads words 1168 to 1176, and `outputStep_boundary` shows two output steps that differ. -/
theorem outputStep_sameBelowLast {P Q : Array Float} (h : SameBelowLast P Q) (N m : UInt64) :
    outputStep Q N m =
      affineLayer Q 1168 8 1 (sixthStep P N m).vlo (sixthStep P N m).vhi (sixthStep P N m).d1lo
        (sixthStep P N m).d1hi (sixthStep P N m).d2lo (sixthStep P N m).d2hi (2 * m + 1) := by
  unfold outputStep
  rw [sixthStep_eq h]

/-- The five equalities at `N = 1024` and `m = 128`, with the arrays free. -/
example {P Q : Array Float} (h : SameBelowLast P Q) :
    coefficients Q 1024 = coefficients P 1024 ∧ lifted Q 128 = lifted P 128 ∧
      fourierStep Q 1024 128 = fourierStep P 1024 128 ∧
      fifthStep Q 1024 128 = fifthStep P 1024 128 ∧
      sixthStep Q 1024 128 = sixthStep P 1024 128 :=
  ⟨coefficients_eq h 1024, lifted_eq h 128, fourierStep_eq h 1024 128, fifthStep_eq h 1024 128,
    sixthStep_eq h 1024 128⟩

#print axioms coefficients_prefix
#print axioms lifted_prefix
#print axioms fourierStep_prefix
#print axioms fifthStep_prefix
#print axioms sixthStep_prefix
#print axioms coefficients_eq
#print axioms lifted_eq
#print axioms fourierStep_eq
#print axioms fifthStep_eq
#print axioms sixthStep_eq
#print axioms outputStep_sameBelowLast

end LearnedBias
