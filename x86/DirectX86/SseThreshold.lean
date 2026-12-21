module

public import DirectX86.SseTruncate

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def point (w : Bool) (x : UInt64) : Value w := Bits.zext (width w) x.toBitVec

def limitWord (w high : Bool) : UInt64 :=
  if high then (if w then 0x43f0000000000000 else 0x5f800000)
  else (if w then 0x43e0000000000000 else 0x5f000000)

def threshold (w : Bool) (k : Nat) := 2^k * unit w

def AtLimit (x : Value w) (n : Nat) : Prop :=
  decode w x = .finite false n ∧ n < ceiling w

theorem limit31 : AtLimit (point false 0x4f000000) (threshold false 31) := by
  unfold AtLimit
  decide +kernel

theorem limit63 (w : Bool) :
    AtLimit (point w (limitWord w false)) (threshold w 63) := by
  unfold AtLimit
  cases w <;> decide +kernel

theorem limit64 (w : Bool) :
    AtLimit (point w (limitWord w true)) (threshold w 64) := by
  unfold AtLimit
  cases w <;> decide +kernel

theorem origin (w : Bool) : AtLimit (point w 0) 0 := by
  unfold AtLimit
  cases w <;> decide +kernel

theorem order_limit (x : Value w) (p : AtLimit y m) :
    order w x y = if nan x then .unordered else compareInt (scaled x) m := by
  rw [order,p.1,ordered (ceiling_pos w) (represents x) (.finite false m p.2),Bool.or_false]
  rfl

theorem flags_above (x : Value w) (p : AtLimit y m) (f : Flags) :
    Cond.aboveOrEqual.holds ((order w x y).flags f) = true ↔
      nan x = false ∧ (m : Int) ≤ scaled x := by
  rw [order_limit x p]
  cases nan x <;> simp [compareInt]
  · split
    · exact iff_of_false (by change ¬false = true; decide) (by omega)
    · split <;> exact iff_of_true rfl (by omega)
  · rfl

theorem flags_nan (x : Value w) (p : AtLimit y m) (f : Flags) :
    Cond.parityEven.holds ((order w x y).flags f) = nan x := by
  rw [order_limit x p]
  cases nan x <;> simp only [compareInt,Bool.false_eq_true,↓reduceIte]
  · split <;> first | rfl | split <;> rfl
  · rfl

theorem flags_zero (x : Value w) (f : Flags) :
    Cond.belowOrEqual.holds ((order w x (point w 0)).flags f) = true ↔
      nan x = true ∨ scaled x ≤ 0 := by
  rw [order_limit x (origin w)]
  cases nan x <;> simp [compareInt]
  · split
    · exact iff_of_true rfl (by omega)
    · split
      · exact iff_of_true rfl (by omega)
      · exact iff_of_false (by change ¬false = true; decide) (by omega)
  · rfl

#print axioms limit64
#print axioms flags_above
#print axioms flags_zero

end LeanExe.X86.Execution.SSE
