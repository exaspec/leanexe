module

public import DirectX86.SseExponent

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def Raw : Bool → Type
  | false => UInt32
  | true => UInt64

def repr : (w : Bool) → Raw w → Bits 64
  | false, x => (x : UInt32).toUInt64.toBitVec
  | true, x => (x : UInt64).toBitVec

def encodeRaw : (w : Bool) → Bool → Nat → Nat → Raw w
  | false => Wasm.IEEE32.encodeFinite
  | true => Wasm.IEEE64.encodeFinite

def infRaw : (w : Bool) → Bool → Raw w
  | false => Wasm.IEEE32.infinity
  | true => Wasm.IEEE64.infinity

theorem raw_inf (w s : Bool) :
    repr w (infRaw w s) = packed w s (infinityCode w) := by
  cases w <;> cases s <;> decide +kernel

def truncate : Bool → Nat → Bits 64
  | false, a => (UInt32.ofNat a).toUInt64.toBitVec
  | true, a => (UInt64.ofNat a).toBitVec

theorem truncate_eq (w : Bool) (a : Nat) :
    truncate w a = Bits.zext 64 (Bits.ofNat (width w) a) := by
  cases w
  · apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat a).toUInt64.toNat = BitVec.toNat ((BitVec.ofNat 32 a).setWidth 64)
    simp
    omega
  · exact (BitVec.setWidth_eq _).symm

theorem raw_formula (w s : Bool) (e m : Nat) :
    repr w (encodeRaw w s e m) = truncate w (signCode w s + e*radix w + m) := by
  cases w <;> rfl

theorem raw_fields (w s : Bool) (e m : Nat) :
    repr w (encodeRaw w s e m) = packed w s (e * radix w + m) :=
  (raw_formula w s e m).trans ((congrArg (truncate w) (Nat.add_assoc _ _ _)).trans (truncate_eq w _))

#print axioms raw_fields

end LeanExe.X86.Execution.SSE
