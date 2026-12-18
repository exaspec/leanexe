module

public import DirectX86.Lower
public import X86Demo.Compiler

@[expose] public section

/-! Instantiate the parameters at emission time. Arithmetic stays in the
expression and executes in the ELF. Rattle prints signed decimal, so the
observable word is the two's-complement interpretation of that integer. -/

open X86 X86.Demo

namespace LeanExe.X86

variable {n : Nat} (args : Fin n → UInt64)

def Term.close (args : Fin n → UInt64) : Term n → Expr
  | .param i => .const (args i).toInt64
  | .literal x => .const x.toInt64
  | .add a b => .bin .add (a.close args) (b.close args)
  | .sub a b => .bin .sub (a.close args) (b.close args)
  | .mul a b => .bin .mul (a.close args) (b.close args)

theorem Term.close_eval (t : Term n) :
    (t.close args).eval = (t.eval args).toInt64 := by
  induction t <;> simp [Term.close, Expr.eval, BinOp.eval, Term.eval, *]

def output (x : UInt64) : String := s!"{x.toInt64}\n"

def emit (m : Wasm.Module) (index : Nat) (args : Fin n → UInt64) : Option (List Byte) :=
  match lower m index n with
  | none => none
  | some t =>
    let bytes := executable (t.close args)
    if fits bytes.length then some bytes else none

end LeanExe.X86
