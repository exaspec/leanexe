module

public import Demos.ATC.RetentionProof

@[expose] public section

namespace Demos.ATC.Retention

def Rule.place : Rule → Nat
  | .general => 1
  | .trainingContent => 8
  | .trainingTerm => 64
  | .incidentContent => 512
  | .incidentTerm => 4096
  | .furnish => 32768

private theorem small (x : Finding) : x.code.toNat < 8 := by
  cases x <;> decide

theorem read_finding (r : Row) (h : r.Canonical) (k : Rule) :
    r.call.1.toNat / k.place % 8 = (finding r k).code.toNat := by
  rw [call_eq r h]
  have a := small (finding r .general)
  have b := small (finding r .trainingContent)
  have c := small (finding r .trainingTerm)
  have d := small (finding r .incidentContent)
  have e := small (finding r .incidentTerm)
  have f := small (finding r .furnish)
  simp only [Row.findings, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  cases k <;> simp only [Rule.place] <;> omega

private theorem flags (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] :
    let n : UInt64 := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
      (if d then 8 else 0) + (if e then 16 else 0)
    (n.toNat % 2 = 1 ↔ a) ∧ (n.toNat / 2 % 2 = 1 ↔ b) ∧ (n.toNat / 4 % 2 = 1 ↔ c) ∧
      (n.toNat / 8 % 2 = 1 ↔ d) ∧ (n.toNat / 16 % 2 = 1 ↔ e) := by
  dsimp only
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> simp_all

theorem read_disposition (r : Row) (h : r.Canonical) :
    let n := r.call.2.toNat
    (n % 2 = 1 ↔ Retain r) ∧ (n / 2 % 2 = 1 ↔ Undetermined r) ∧
      (n / 4 % 2 = 1 ↔ Contradictory r) ∧ (n / 8 % 2 = 1 ↔ Incomplete r) ∧
      (n / 16 % 2 = 1 ↔ TermsEnded r) := by
  rw [call_eq r h]
  exact flags _ _ _ _ _

end Demos.ATC.Retention
