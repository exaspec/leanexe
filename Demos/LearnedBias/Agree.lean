module

public import LeanExe.ProofKit.F64Bits

@[expose] public section

/-!
The hypothesis of the learned-bias example: two parameter arrays of the learned Poisson checker, of
1,177 words each, that agree bit for bit at every natural index below 1176, the position of the
output layer's bias.  Bit equality separates `+0.0` from `-0.0`, which equality of real values and
`==` identify.  Lean's model of `Float` has a single NaN, so equal bits and equal floats coincide
(`SameBelowLast.get_eq`), and `sameBelowLast_iff` characterizes the pairs: `Q` is `P` with its last
word replaced.
-/

namespace LearnedBias

/-- `P` and `Q` hold 1,177 words each and agree bit for bit at every natural index below 1176. -/
def SameBelowLast (P Q : Array Float) : Prop :=
  P.size = 1177 ∧ Q.size = 1177 ∧ ∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits

theorem SameBelowLast.size_eq {P Q : Array Float} (h : SameBelowLast P Q) : P.size = Q.size :=
  h.1.trans h.2.1.symm

/-- Equal bits give equal elements. -/
theorem SameBelowLast.get_eq {P Q : Array Float} (h : SameBelowLast P Q) {i : ℕ} (hi : i < 1176) :
    P[i]! = Q[i]! := by
  rw [← LeanExe.ProofKit.F64Bits.ofBits_toBits P[i]!,
    ← LeanExe.ProofKit.F64Bits.ofBits_toBits Q[i]!, h.2.2 i hi]

/-- For `P` of 1,177 words, `SameBelowLast P Q` holds exactly when `Q` is `P` with its last word
replaced. -/
theorem sameBelowLast_iff {P Q : Array Float} (hP : P.size = 1177) :
    SameBelowLast P Q ↔ ∃ b : Float, Q = P.set! 1176 b := by
  constructor
  · intro h
    refine ⟨Q[1176]!, Array.ext (by rw [Array.size_set!, hP, h.2.1]) fun i hQ hS => ?_⟩
    rw [← getElem!_pos Q i hQ, ← getElem!_pos (P.set! 1176 Q[1176]!) i hS]
    rcases Nat.lt_or_ge i 1176 with hi | hi
    · rw [Array.getElem!_set!_ne _ _ _ _ (by omega), h.get_eq hi]
    · have hQ' : i < 1177 := h.2.1 ▸ hQ
      obtain rfl : i = 1176 := by omega
      rw [Array.getElem!_set!_self _ _ _ (by omega)]
  · rintro ⟨b, rfl⟩
    refine ⟨hP, by rw [Array.size_set!, hP], fun i hi => ?_⟩
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]

/-- Replacing the last word of an array of 1,177 words gives a pair of `SameBelowLast`. -/
theorem sameBelowLast_set {P : Array Float} (hP : P.size = 1177) (b : Float) :
    SameBelowLast P (P.set! 1176 b) :=
  (sameBelowLast_iff hP).mpr ⟨b, rfl⟩

#print axioms sameBelowLast_iff
#print axioms sameBelowLast_set
#print axioms SameBelowLast.get_eq

end LearnedBias
