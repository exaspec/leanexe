module

public import Library.Numerics.Poisson.Learned.Spec

@[expose] public section

/-!
The exact model of the learned Poisson checker's network under a change of the output layer's bias.
`netMap_prefix` states that, after each of the first six layers, every channel below the layer's
width depends only on the real values of the parameter words below 1168, for every period and every
input family.  The restriction to channels below the width is needed: an affine layer's channel
`c` reads its bias at `off + cout cin + c`, so channel 16 after the fifth layer reads word 1176.
`netMap_last_bias` follows from it and the output layer `y = Σ_{j<8} w_j z_j + b` with `b` at word
1176, and `netMap_last_bias_of_bits` states it under bit agreement.  `prediction_last_bias`,
`prediction_last_bias_fun`, and `prediction_set_last` state the result for the checker's
prediction.  `layer_one` to `layer_seven` write each layer of `netMap` at
the literal kinds, widths, modes, and offsets.
-/

namespace LearnedBias

open CodeLib.IEEE64 (value)
open Library.Numerics.Fourier.Fno (netMap layerMap affineMap spectralMap multAt par offset)
open Library.Numerics.Fourier.Spectral (spectralSum)
open Library.Numerics.Poisson.Learned (kinds widths modes prediction forcing)

/-! ### Congruences of the exact layers -/

/-- An affine channel depends on its row of weights, its bias, and the first `cin` input channels
only. -/
theorem affineMap_congr {P Q : Array Float} {off cin cout c : ℕ} {z z' : ℕ → ℝ → ℝ}
    (hw : ∀ j : ℕ, j < cin → par P (off + c * cin + j) = par Q (off + c * cin + j))
    (hb : par P (off + cout * cin + c) = par Q (off + cout * cin + c))
    (hz : ∀ j : ℕ, j < cin → z j = z' j) :
    affineMap P off cin cout z c = affineMap Q off cin cout z' c := by
  funext x
  unfold affineMap
  rw [hb, Finset.sum_congr rfl fun j hj => by
    rw [hw j (Finset.mem_range.mp hj), hz j (Finset.mem_range.mp hj)]]

/-- The spectral sum depends on the multipliers of the modes `|k| ≤ K` only. -/
private theorem spectralSum_congr {L : ℝ} {K : ℕ} {R R' ζ : ℤ → ℂ}
    (h : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, R k = R' k) (m : ℕ) (x : ℝ) :
    spectralSum L K R ζ m x = spectralSum L K R' ζ m x := by
  unfold spectralSum
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- The multipliers of the modes `|k| ≤ K` read the words `re + t` and `im + t` for `t < 2K + 1`. -/
theorem multAt_congr {P Q : Array Float} {re im K : ℕ}
    (h : ∀ t : ℕ, t < 2 * K + 1 →
      par P (re + t) = par Q (re + t) ∧ par P (im + t) = par Q (im + t)) :
    ∀ k ∈ Finset.Icc (-(K : ℤ)) K, multAt P re im K k = multAt Q re im K k := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := h (k + K).toNat (by omega)
  unfold multAt
  rw [h1, h2]

/-- A spectral channel depends on its multipliers and the first `cin` input channels only. -/
theorem spectralMap_congr {P Q : Array Float} {offR cin cout K c : ℕ} {L : ℝ} {z z' : ℕ → ℝ → ℝ}
    (hm : ∀ j : ℕ, j < cin → ∀ t : ℕ, t < 2 * K + 1 →
      par P (offR + (c * cin + j) * (2 * K + 1) + t) =
          par Q (offR + (c * cin + j) * (2 * K + 1) + t) ∧
        par P (offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + t) =
          par Q (offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + t))
    (hz : ∀ j : ℕ, j < cin → z j = z' j) :
    spectralMap P offR cin cout K L z c = spectralMap Q offR cin cout K L z' c := by
  funext x
  unfold spectralMap
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [hz j hj, spectralSum_congr (multAt_congr (hm j hj)) 0 x]

/-! ### The layers at the literal shapes -/

theorem netMap_succ (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) (l : ℕ) :
    netMap P kinds widths modes L z (l + 1) =
      layerMap P kinds[l]!.toNat widths[l]!.toNat widths[l + 1]!.toNat modes[l]!.toNat
        (offset kinds widths modes l) L (netMap P kinds widths modes L z l) := rfl

theorem layer_one (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 1 = affineMap P 0 1 8 z := by
  rw [netMap_succ P L z 0, show kinds[0]!.toNat = 0 by decide, show widths[0]!.toNat = 1 by decide,
    show widths[0 + 1]!.toNat = 8 by decide, show modes[0]!.toNat = 0 by decide,
    show offset kinds widths modes 0 = 0 by decide +kernel]
  rfl

theorem layer_two (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 2 =
      fun c x => Real.tanh (netMap P kinds widths modes L z 1 c x) := by
  rw [netMap_succ P L z 1, show kinds[1]!.toNat = 1 by decide]
  rfl

theorem layer_three (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 3 = affineMap P 16 8 4 (netMap P kinds widths modes L z 2) := by
  rw [netMap_succ P L z 2, show kinds[2]!.toNat = 0 by decide, show widths[2]!.toNat = 8 by decide,
    show widths[2 + 1]!.toNat = 4 by decide, show modes[2]!.toNat = 0 by decide,
    show offset kinds widths modes 2 = 16 by decide +kernel]
  rfl

theorem layer_four (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 4 = fun c x =>
      affineMap P 52 4 4 (netMap P kinds widths modes L z 3) c x +
        spectralMap P 72 4 4 16 L (netMap P kinds widths modes L z 3) c x := by
  rw [netMap_succ P L z 3, show kinds[3]!.toNat = 2 by decide, show widths[3]!.toNat = 4 by decide,
    show widths[3 + 1]!.toNat = 4 by decide, show modes[3]!.toNat = 16 by decide,
    show offset kinds widths modes 3 = 52 by decide +kernel]
  rfl

theorem layer_five (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 5 =
      affineMap P 1128 4 8 (netMap P kinds widths modes L z 4) := by
  rw [netMap_succ P L z 4, show kinds[4]!.toNat = 0 by decide, show widths[4]!.toNat = 4 by decide,
    show widths[4 + 1]!.toNat = 8 by decide, show modes[4]!.toNat = 0 by decide,
    show offset kinds widths modes 4 = 1128 by decide +kernel]
  rfl

theorem layer_six (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 6 =
      fun c x => Real.tanh (netMap P kinds widths modes L z 5 c x) := by
  rw [netMap_succ P L z 5, show kinds[5]!.toNat = 1 by decide]
  rfl

theorem layer_seven (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) :
    netMap P kinds widths modes L z 7 =
      affineMap P 1168 8 1 (netMap P kinds widths modes L z 6) := by
  rw [netMap_succ P L z 6, show kinds[6]!.toNat = 0 by decide, show widths[6]!.toNat = 8 by decide,
    show widths[6 + 1]!.toNat = 1 by decide, show modes[6]!.toNat = 0 by decide,
    show offset kinds widths modes 6 = 1168 by decide +kernel]
  rfl

/-- Channel `c` after six layers: `tanh` of row `c` of the fifth layer, whose bias is word
`1160 + c`. -/
theorem channel_six (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) (c : ℕ) (x : ℝ) :
    netMap P kinds widths modes L z 6 c x =
      Real.tanh ((∑ j ∈ Finset.range 4,
        par P (1128 + c * 4 + j) * netMap P kinds widths modes L z 4 j x) + par P (1160 + c)) := by
  rw [layer_six, layer_five]
  rfl

/-- The output channel: the weights at words 1168 to 1175 on the eight channels after six layers,
and the bias at word 1176. -/
theorem output_eq (P : Array Float) (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    netMap P kinds widths modes L z 7 0 x =
      (∑ j ∈ Finset.range 8, par P (1168 + j) * netMap P kinds widths modes L z 6 j x) +
        par P 1176 := by
  rw [layer_seven]
  unfold affineMap
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.reduceAdd]

/-! ### The first six layers and the output -/

/-- The first six layers of the exact model read only the words below 1168: for two arrays whose
words below 1168 have equal real values, every channel below a layer's width agrees after each of
the first six layers, for every period `L` and every input family `z`. -/
theorem netMap_prefix {P Q : Array Float} (h : ∀ i : ℕ, i < 1168 → par P i = par Q i)
    (L : ℝ) (z : ℕ → ℝ → ℝ) {l : ℕ} (hl : l ≤ 6) {c : ℕ} (hc : c < widths[l]!.toNat) :
    netMap Q kinds widths modes L z l c = netMap P kinds widths modes L z l c := by
  have h' : ∀ i : ℕ, i < 1168 → par Q i = par P i := fun i hi => (h i hi).symm
  have s1 : ∀ c : ℕ, c < 8 →
      netMap Q kinds widths modes L z 1 c = netMap P kinds widths modes L z 1 c := by
    intro c hc
    rw [layer_one, layer_one]
    exact affineMap_congr (fun j hj => h' _ (by omega)) (h' _ (by omega)) fun _ _ => rfl
  have s2 : ∀ c : ℕ, c < 8 →
      netMap Q kinds widths modes L z 2 c = netMap P kinds widths modes L z 2 c := by
    intro c hc
    rw [layer_two, layer_two]
    dsimp only
    rw [s1 c hc]
  have s3 : ∀ c : ℕ, c < 4 →
      netMap Q kinds widths modes L z 3 c = netMap P kinds widths modes L z 3 c := by
    intro c hc
    rw [layer_three, layer_three]
    exact affineMap_congr (fun j hj => h' _ (by omega)) (h' _ (by omega))
      fun j hj => s2 j (by omega)
  have s4 : ∀ c : ℕ, c < 4 →
      netMap Q kinds widths modes L z 4 c = netMap P kinds widths modes L z 4 c := by
    intro c hc
    rw [layer_four, layer_four]
    dsimp only
    rw [affineMap_congr (fun j hj => h' _ (by omega)) (h' _ (by omega))
        fun j hj => s3 j (by omega),
      spectralMap_congr (fun j hj t ht => ⟨h' _ (by omega), h' _ (by omega)⟩)
        fun j hj => s3 j (by omega)]
  have s5 : ∀ c : ℕ, c < 8 →
      netMap Q kinds widths modes L z 5 c = netMap P kinds widths modes L z 5 c := by
    intro c hc
    rw [layer_five, layer_five]
    exact affineMap_congr (fun j hj => h' _ (by omega)) (h' _ (by omega))
      fun j hj => s4 j (by omega)
  have s6 : ∀ c : ℕ, c < 8 →
      netMap Q kinds widths modes L z 6 c = netMap P kinds widths modes L z 6 c := by
    intro c hc
    rw [layer_six, layer_six]
    dsimp only
    rw [s5 c hc]
  interval_cases l
  · rfl
  · exact s1 c (by rwa [show widths[1]!.toNat = 8 by decide] at hc)
  · exact s2 c (by rwa [show widths[2]!.toNat = 8 by decide] at hc)
  · exact s3 c (by rwa [show widths[3]!.toNat = 4 by decide] at hc)
  · exact s4 c (by rwa [show widths[4]!.toNat = 4 by decide] at hc)
  · exact s5 c (by rwa [show widths[5]!.toNat = 8 by decide] at hc)
  · exact s6 c (by rwa [show widths[6]!.toNat = 8 by decide] at hc)

/-- For two arrays whose words below 1176 have equal real values, the output channel of the exact
model of all seven layers differs by the difference of the real values of word 1176, for every
period, input family, and point. -/
theorem netMap_last_bias {P Q : Array Float} (h : ∀ i : ℕ, i < 1176 → par P i = par Q i)
    (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    netMap Q kinds widths modes L z 7 0 x =
      netMap P kinds widths modes L z 7 0 x + (par Q 1176 - par P 1176) := by
  rw [output_eq, output_eq]
  have e : ∑ j ∈ Finset.range 8, par Q (1168 + j) * netMap Q kinds widths modes L z 6 j x =
      ∑ j ∈ Finset.range 8, par P (1168 + j) * netMap P kinds widths modes L z 6 j x :=
    Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.mp hj
      rw [h (1168 + j) (by omega), netMap_prefix (fun i hi => h i (by omega)) L z (l := 6) le_rfl
        (by rw [show widths[6]!.toNat = 8 by decide]; exact hj)]
  rw [e]
  ring

/-- `netMap_last_bias` under bit agreement below 1176, for every period, input family, and
point. -/
theorem netMap_last_bias_of_bits {P Q : Array Float}
    (h : ∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits) (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    netMap Q kinds widths modes L z 7 0 x =
      netMap P kinds widths modes L z 7 0 x + (par Q 1176 - par P 1176) :=
  netMap_last_bias (fun i hi => by unfold par; rw [h i hi]) L z x

/-- For arrays that agree bit for bit below 1176, the prediction of `Q` is the prediction of `P`
plus the difference of the last words' real values. -/
theorem prediction_last_bias {P Q : Array Float}
    (h : ∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits) (x : ℝ) :
    prediction Q x = prediction P x + (par Q 1176 - par P 1176) :=
  netMap_last_bias_of_bits h 1 (fun _ => forcing) x

/-- `prediction_last_bias` as an equation of functions, for rewriting where the prediction appears
unapplied, as in `Library.Numerics.Poisson.Learned.Encloses6`. -/
theorem prediction_last_bias_fun {P Q : Array Float}
    (h : ∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits) :
    prediction Q = fun x => prediction P x + (par Q 1176 - par P 1176) :=
  funext (prediction_last_bias h)

/-- Replacing only the last word of an array of 1,177 words shifts the prediction by the change of
that word's real value. -/
theorem prediction_set_last {P : Array Float} (hP : P.size = 1177) (b : Float) :
    prediction (P.set! 1176 b) = fun x => prediction P x + (value b.toBits - par P 1176) := by
  have hb : par (P.set! 1176 b) 1176 = value b.toBits := by
    unfold par
    rw [Array.getElem!_set!_self _ _ _ (by omega)]
  rw [← hb]
  exact prediction_last_bias_fun fun i hi => by rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]

#print axioms netMap_prefix
#print axioms netMap_last_bias
#print axioms netMap_last_bias_of_bits
#print axioms prediction_last_bias
#print axioms prediction_last_bias_fun
#print axioms prediction_set_last

end LearnedBias
