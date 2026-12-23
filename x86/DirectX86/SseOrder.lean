module

public import DirectX86.SseFields

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

inductive Represents (bound : Nat) : FloatValue → Bool → Int → Prop
  | nan (b : Bool) (n : Int) : Represents bound (.nan b) true n
  | infinity (s : Bool) : Represents bound (.infinity s) false (signed s bound)
  | finite (s : Bool) (n : Nat) (lt : n < bound) : Represents bound (.finite s n) false (signed s n)

theorem represents (x : Value w) :
    Represents (ceiling w) (decode w x) (nan x) (scaled x) := by
  rw [value]
  unfold scaled
  cases hn : nan x
  · simp only [Bool.false_eq_true,↓reduceIte]
    split
    · rename_i hi
      rw [infinity_magnitude hi]
      exact .infinity _
    · rename_i hi
      refine .finite _ _ (finite_bound x (Nat.lt_of_le_of_ne (exp_le x) ?_))
      intro same
      simp [nan,same] at hn
      simp [infinite,same,hn] at hi
  · exact .nan _ _

def compareInt (a b : Int) : FloatOrder :=
  if a < b then .less else if a = b then .equal else .greater

theorem finite_order (s t : Bool) (m n : Nat) :
    Ieee.compare (.finite s m) (.finite t n) = compareInt (signed s m) (signed t n) := by
  by_cases eq : m = n <;> by_cases lt : n < m <;> cases s <;> cases t <;>
    simp [Ieee.compare,Ieee.isNan,Ieee.sub,Ieee.add,Ieee.negate,
      compareInt,signed,eq,lt] <;>
    repeat' first | rfl | omega | split

theorem ordered {p q : FloatValue} {a b : Int} {u v : Bool}
    (positive : 0 < n) (l : Represents n p u a) (r : Represents n q v b) :
    Ieee.compare p q = if u || v then .unordered else compareInt a b := by
  cases l <;> cases r
  all_goals try first | rfl | exact finite_order ..
  case' infinity.infinity => rename_i s t; cases s <;> cases t
  case' infinity.finite => rename_i s t k lt; cases s <;> cases t
  case' finite.infinity => rename_i s k lt t; cases s <;> cases t
  all_goals
    simp [Ieee.compare,Ieee.isNan,Ieee.sub,Ieee.add,Ieee.negate,compareInt,signed]
    repeat' first | rfl | omega | split

theorem Test.source (t : Test) (x y : Value w) :
    t.answer w x y =
      if nan x || nan y then false else match t with
        | .eq => scaled x == scaled y
        | .lt => decide (scaled x < scaled y)
        | .le => decide (scaled x ≤ scaled y) := by
  unfold Test.answer order
  rw [ordered (ceiling_pos w) (represents x) (represents y)]
  cases t <;> dsimp only [compareInt] <;> split
  all_goals try rfl
  all_goals split
  all_goals try split
  all_goals
    first
      | apply Eq.trans (b := true) (by rfl)
      | apply Eq.trans (b := false) (by rfl)
    simp; omega

#print axioms Test.source

end LeanExe.X86.Execution.SSE
