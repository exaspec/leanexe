module

public import DirectX86.SseHigh

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def computed (op : Calculation) (x y : Value w) :=
  (arithmetic w op.op Mxcsr.initial x y).value

theorem finite_bits (op : Calculation) {a b : Bool} {j k : Nat}
    (hx : decode w x = .finite a j) (hy : decode w y = .finite b k)
    (eq : exactOp w op (.finite a j) (.finite b k) = .ratio s m n) :
    bits (computed op x y) = ratio w s m n := by
  have eval : arithmetic w op.op Mxcsr.initial x y =
      Ieee.binary (format w) Mxcsr.initial (exactOp w op) x y := by
    cases w <;> cases op <;> rfl
  have a' : Ieee.unpack (format w) Mxcsr.initial x = _ := hx
  have b' : Ieee.unpack (format w) Mxcsr.initial y = _ := hy
  rw [computed,eval]
  simp only [Ieee.binary,Ieee.operate,List.find?_cons,a',b',Ieee.isNan,eq,
    List.find?_nil,Ieee.finish]
  exact round_bits _ _ _ _

theorem double_half (w : Bool) (lo : 2^63 ≤ n) (hi : n < 2^64) :
    let x := fromSigned w (halfOdd n)
    bits (computed .add x x) = (fromSigned w n).zext 64 := by
  obtain ⟨l,h⟩ := half_limit lo hi
  have d := half_decoded w l h
  exact (finite_bits .add d d (s := false) (m := highUnits w (halfOdd n) + highUnits w (halfOdd n))
    (n := 1) rfl).trans (wide_recode w lo hi)

#print axioms double_half
#print axioms finite_bits

end LeanExe.X86.Execution.SSE
