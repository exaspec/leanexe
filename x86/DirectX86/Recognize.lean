module

public import DirectX86.StackCheck

/-! Recover an i64 expression from a source function. The order of the
operands matters, in particular for subtraction. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot

def combine (op : BinOp) : List Expr → Option (List Expr)
  | right :: left :: rest => some (.bin op left right :: rest)
  | _ => none

def parseStep (stack : List Expr) : Wasm.Instruction → Option (List Expr)
  | .localGet i => some (.read i :: stack)
  | .constI64 x => some (.lit x :: stack)
  | .addI64 => combine .add stack
  | .subI64 => combine .sub stack
  | .mulI64 => combine .mul stack
  | .andI64 => combine .and stack
  | .orI64 => combine .or stack
  | .xorI64 => combine .xor stack
  | _ => none

def recognize (fn : Wasm.Function) : Option Expr := do
  let k := fn.params.length
  guard (k ≤ 8 && decide (fn.params = List.replicate k .i64) &&
    fn.locals.isEmpty && decide (fn.results = [.i64]))
  let [t] ← fn.body.foldlM parseStep [] | none
  return t

def stackBytes (k : Nat) (t : Expr) : List UInt8 :=
  Native.argumentsBytes k ++ (t.bytes k ++ Copy.normalBytes k)

def checkExpr (fn : Wasm.Function) (size : Nat) (t : Expr) : Bool :=
  let k := fn.params.length
  let n := size / 8
  k < n && t.accepts fn.params n k && (List.range k).all Copy.checkArg && Copy.checkResult k

end LeanExe.X86.Slot
