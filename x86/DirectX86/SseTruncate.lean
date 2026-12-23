module

public import DirectX86.SseDouble
public import DirectX86.SseOrder

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def unit (w : Bool) := 2^scale w
def whole (x : Value w) := magnitude x / unit w

theorem positive (w : Bool) : 0 < unit w := Nat.two_pow_pos _

theorem finite_trunc (dst : Bool) (h : decode w x = .finite s m) :
    toSigned w dst x =
      if (if s then 2^(width dst-1) else 2^(width dst-1)-1) < m / unit w
      then Bits.ofNat (width dst) (2^(width dst-1))
      else if s then 0#(width dst) - Bits.ofNat (width dst) (m / unit w)
      else Bits.ofNat (width dst) (m / unit w) := by
  have eq : Ieee.unpack (format w) {Mxcsr.initial with mode := .towardZero} x =
      .finite s m := h
  simp only [toSigned,Ieee.toSigned,eq,Ieee.toInteger,Ieee.roundDiv,Ieee.away,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,ltb_iff,apply_ite FloatResult.value]
  rfl

theorem inf_trunc (dst : Bool) (h : decode w x = .infinity s) :
    toSigned w dst x = Bits.ofNat (width dst) (2^(width dst-1)) := by
  have eq : Ieee.unpack (format w) {Mxcsr.initial with mode := .towardZero} x =
      .infinity s := h
  rw [toSigned,Ieee.toSigned,eq]
  rfl

theorem trunc_pos (dst : Bool) (h : decode w x = .finite false m)
    (bound : m < 2^(width dst-1) * unit w) :
    toSigned w dst x = Bits.ofNat (width dst) (m / unit w) := by
  have lt := (Nat.div_lt_iff_lt_mul (positive w)).mpr bound
  rw [finite_trunc dst h]
  simp only [Bool.false_eq_true,↓reduceIte,ite_eq_right (by omega : ¬ 2^(width dst - 1) - 1 < m/unit w)]

theorem finite_iff (hn : nan x = false) :
    (exponent x != top w) = true ↔ infinite x = false := by
  simp [nan] at hn
  simp [infinite]
  omega

def truncInt (x : Value w) :=
  if exponent x != top w then some (signed (negative x) (whole x)) else none

theorem trunc_finite (hn : nan x = false) (hi : infinite x = false) :
    truncInt x = some (signed (negative x) (whole x)) :=
  ite_eq_left ((finite_iff hn).mpr hi)

theorem trunc_inf (hi : infinite x = true) : truncInt x = none := by
  simp [truncInt,beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hi).1]

#print axioms finite_trunc
#print axioms trunc_pos
#print axioms trunc_finite

end LeanExe.X86.Execution.SSE
