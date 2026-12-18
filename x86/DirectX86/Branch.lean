module

public import DirectX86.Decision
public import DirectX86.Select

@[expose] public section

open X86 X86.Demo

namespace LeanExe.X86

variable {n : Nat}

def Decision.close (args : Fin n → UInt64) : Decision n → Expr
  | .arg i => .const (args i).toInt64
  | .lt i j yes no =>
    chooseLT (.const (args i).toInt64) (.const (args j).toInt64) (yes.close args) (no.close args)

theorem Decision.close_eval (args : Fin n → UInt64) (t : Decision n) :
    (t.close args).eval = (t.eval args).toInt64 := by
  induction t with
  | arg => rfl
  | lt i j yes no iy ino =>
    simp only [close, chooseLT_eval, Expr.eval, UInt64.toUInt64_toInt64, iy, ino, eval]
    split <;> rfl

/-- Limit the depth by the number of available scratch locals. -/
def lowerBranch (m : Wasm.Module) (index arity : Nat) : Option (Decision arity) := do
  let f ← m.funcs[index]?
  if m.imports = [] ∧ f.params = List.replicate arity .i64 ∧ f.results = [.i64] then
    Decision.parse arity f.locals.length arity f.body
  else none

def emitBranch (m : Wasm.Module) (index : Nat) (args : Fin n → UInt64) : Option (List Byte) :=
  match lowerBranch m index n with
  | none => none
  | some t =>
    let bytes := executable (t.close args)
    if fits bytes.length then some bytes else none

#print axioms Decision.close_eval

end LeanExe.X86
