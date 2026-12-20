module

public import DirectX86.ControlFlatOps
public import DirectX86.ControlFlatScope
public import DirectX86.ControlChoice

/-! A local frame may be packed through guards, complete loops and either branch. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control.Flat

theorem choice {g p q : Program} {pred : Condition} {rs : List ValueType}
    (a : Uniform g) (b : Uniform p) (c : Uniform q) :
    Uniform (Control.choice g p q pred rs) :=
  append a (cons (predicate pred) (cons (branch b c) empty))

theorem iterate {g p : Program} (pred : Condition) (a : Uniform g) (b : Uniform p) :
    Uniform [whileLT g p pred] :=
  cons (block (cons (loop (append a (cons (predicate pred)
    (cons (breakIf 1) (append b (cons (br 0) empty)))))) empty)) empty

#print axioms choice
#print axioms iterate

end LeanExe.X86.Native.Control.Flat
