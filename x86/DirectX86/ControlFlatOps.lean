module

public import DirectX86.ControlFlatLinear
public import DirectX86.ControlSeries

/-! Local numbering is preserved by checked word instructions, including
the operand prefix underneath a nested call. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control.Flat
open LeanExe.X86.Slot

theorem linear {p : Program} {k n h : Nat} {a : Linear.Effect}
    (ok : Linear.analyze k n h p = some a) : Uniform p := by
  induction p generalizing h a with
  | nil => exact empty
  | cons i p ih =>
    rw [Linear.analyze] at ok
    obtain ⟨op, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, rest, _⟩ := Option.bind_eq_some_iff.mp ok
    rw [← Linear.parsed found]
    exact cons (linearOp op) (ih rest)

theorem series {m : Module} {im : Image} {entry arity k n want last off h : Nat}
    {body : List UInt8} {p : Program}
    (s : Series m im entry arity k n body want last off h p) : Uniform p := by
  induction s with
  | done _ valid _ _ _ => exact linear valid
  | mixed _ valid _ chunk _ _ ih =>
    exact append (linear valid) (append chunk.packed ih)
  | step _ _ _ valid _ _ _ _ _ ih => exact append (linear valid) (cons (call _) ih)

#print axioms predicate
#print axioms series

end LeanExe.X86.Native.Control.Flat
