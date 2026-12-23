module

public import DirectX86.StackCheck
public import DirectX86.SelectBody

/-! A machine-readable specification of the loads, tree and result
store in the register path. -/

@[expose] public section

open X86 X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Slot LeanExe.X86.Runtime

def target : Nat → Gpr
  | 0 => .rdi
  | 1 => .rsi
  | _ => .rdx

def inputsCode : Nat → Code
  | 0 => []
  | k+1 => inputsCode k ++ [load (target k) (disp k)]

def outputBytes (k : Nat) : List UInt8 :=
  [0x48,0x89,0x84,0x24] ++ Native.word (8*k)

def body {k : Nat} (t : Tree k) : List UInt8 :=
  (assemble (inputsCode k ++ t.code)).map UInt8.ofBitVec ++ outputBytes k

end LeanExe.X86.Register
