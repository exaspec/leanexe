module

public import DirectX86.Stack

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

deriving instance ReflBEq, LawfulBEq for GcHeapType
deriving instance ReflBEq, LawfulBEq for ValueType

theorem eq_of_stack {s t : Stack} (h : (s != t) = false) : s = t := by
  simpa using h

#print axioms eq_of_stack

end LeanExe.X86.Native.Interval
