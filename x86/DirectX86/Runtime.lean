module

public import DirectX86.Inline
public import DirectX86.Branch
public import LeanExe.Encoding.Decode

@[expose] public section

/-! Position-independent function bodies for up to three System V AMD64
integer arguments. Keep the input registers available for repeated reads.
The only temporary registers are RAX, RCX and R8. -/

open X86 X86.Demo X86.Gpr

namespace LeanExe.X86.Runtime

inductive Tree (n : Nat) where
  | arg (i : Fin n)
  | const (x : Int64)
  | un (op : UnOp) (x : Tree n)
  | bin (op : BinOp) (a b : Tree n)
  | selectNegative (test yes no : Tree n)

variable {n : Nat}

def reg (i : Fin n) : Gpr :=
  match i.val with
  | 0 => rdi
  | 1 => rsi
  | _ => rdx

def Tree.close (args : Fin n → UInt64) : Tree n → Expr
  | .arg i => .const (args i).toInt64
  | .const x => .const x
  | .un op x => .un op (x.close args)
  | .bin op a b => .bin op (a.close args) (b.close args)
  | .selectNegative test yes no => .selectNegative (test.close args) (yes.close args) (no.close args)

def Tree.code : Tree n → Code
  | .arg i => [mov rax (reg i)]
  | .const x => [movImm rax x.toBitVec]
  | .un op x => x.code ++ [op.instr rax]
  | .bin op a b => b.code ++ [push rax] ++ a.code ++ [pop rcx, op.instr rax rcx]
  | .selectNegative test yes no =>
    no.code ++ [push rax] ++ yes.code ++ [push rax] ++ test.code ++
      [mov r8 rax, pop rcx, pop rax] ++ ifNegative r8 [mov rax rcx]

def arithmetic : Term n → Tree n
  | .param i => .arg i
  | .literal x => .const x.toInt64
  | .add a b => .bin .add (arithmetic a) (arithmetic b)
  | .sub a b => .bin .sub (arithmetic a) (arithmetic b)
  | .mul a b => .bin .mul (arithmetic a) (arithmetic b)

def decision : Decision n → Tree n
  | .arg i => .arg i
  | .lt i j yes no =>
    let x := Tree.arg i
    let y := Tree.arg j
    let test := Tree.bin .or (.bin .and (.un .not x) y)
      (.bin .and (.un .not (.bin .xor x y)) (.bin .sub x y))
    .selectNegative test (decision yes) (decision no)

theorem arithmetic_close (args : Fin n → UInt64) (t : Term n) :
    (arithmetic t).close args = t.close args := by
  induction t <;> simp only [arithmetic, Tree.close, Term.close, *]

theorem decision_close (args : Fin n → UInt64) (t : Decision n) :
    (decision t).close args = t.close args := by
  induction t <;> simp only [decision, Tree.close, Decision.close, chooseLT, *]

def lowerFunction (m : Wasm.Module) (index n : Nat) : Option (Tree n) :=
  if n ≤ 3 then
    match lowerCalls m index n with
    | some t => some (arithmetic t)
    | none => (lowerBranch m index n).map decision
  else none

def ret : Instr := .branch (.ret .b64 0#16)

def functionBytes (t : Tree n) : List Byte := assemble (t.code ++ [ret])

def fromWasm (src : ByteArray) (name : String) : Except String (List Byte) := do
  let m ← (Wasm.Encoding.decode src).mapError fun e => s!"Wasm decode error: {repr e}"
  let some index := m.findExport name | throw s!"no function export named {name}"
  let some f := m.funcs[index]? | throw "invalid function index"
  let some t := lowerFunction m index f.numParams | throw s!"unsupported function {name}"
  return functionBytes t

end LeanExe.X86.Runtime
