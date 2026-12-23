module

public import DirectX86.FrameCheck
public import DirectX86.Stack

/-! Shared executable checks for i64 stack expressions. The module
compiler and the linked-file proofs use the same encoding predicates. -/

@[expose] public section

open X86 X86.Insn X86.Demo

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

def load (g : Gpr) (d : Bits 64) : Instr :=
  .move (.mov .b64 (.reg (.low g) (.mem ⟨.ss, .regs (some .rsp) none, d, .b64⟩)))

def store (d : Bits 64) : Instr :=
  .move (.mov .b64 (.mem ⟨.ss, .regs (some .rsp) none, d, .b64⟩ (.reg (.low .rax))))

def source : BinOp → Wasm.Instruction
  | .add => .addI64
  | .sub => .subI64
  | .mul => .mulI64
  | .and => .andI64
  | .or => .orI64
  | .xor => .xorI64

def disp (slot : Nat) : Bits 64 := Bits.ofNat 64 (8 * slot)

def check (op : BinOp) (slot : Nat) (bytes : List Byte) : Bool :=
  let len := (assemble [op.instr .rax .rcx]).length
  bytes.length == 16 + len + 8 &&
    matchesOp bytes 0 8 (load .rax (disp slot)) &&
    matchesOp bytes 8 8 (load .rcx (disp (slot+1))) &&
    matchesOp bytes 16 len (op.instr .rax .rcx) &&
    matchesOp bytes (16+len) 8 (store (disp slot))

def pairBytes (bs : List UInt8) (pos : Nat) : List UInt8 :=
  ([0x48,0x8b,0x84,0x24] : List UInt8) ++ Native.word (8*pos) ++
  (([0x48,0x8b,0x8c,0x24] : List UInt8) ++ Native.word (8*(pos+1))) ++
  bs ++ (([0x48,0x89,0x84,0x24] : List UInt8) ++ Native.word (8*pos))

def block (op : BinOp) (pos : Nat) : List UInt8 :=
  pairBytes (binaryBytes op) pos

def verified (op : BinOp) (pos : Nat) : Bool :=
  8 * (pos+2) < 2^31 && check op pos ((block op pos).map UInt8.toBitVec)

def pushLocal (i dst : Nat) : List UInt8 :=
  ([0x48,0x8b,0x84,0x24] : List UInt8) ++ word (8*i) ++
    (([0x48,0x89,0x84,0x24] : List UInt8) ++ word (8*dst))

def pushLiteral (x : UInt64) (dst : Nat) : List UInt8 :=
  ([0x48,0xb8] : List UInt8) ++ le 8 x.toNat ++
    (([0x48,0x89,0x84,0x24] : List UInt8) ++ word (8*dst))

inductive Input
  | localWord (i : Nat)
  | literal (x : UInt64)

def Input.instr : Input → Instr
  | .localWord i => load .rax (disp i)
  | .literal x => movImm .rax x.toBitVec

def Input.width : Input → Nat
  | .localWord _ => 8
  | .literal _ => 10

def checkFill (code : List Byte) (off dst : Nat) (arg : Input) : Bool :=
  matchesOp code off arg.width arg.instr &&
    matchesOp code (off+arg.width) 8 (store (disp dst))

inductive Expr where
  | read (i : Nat)
  | lit (x : UInt64)
  | bin (op : BinOp) (left right : Expr)

namespace Expr

def program : Expr → Wasm.Program
  | .read i => [.localGet i]
  | .lit x => [.constI64 x]
  | .bin op l r => l.program ++ r.program ++ [source op]

def bytes (dst : Nat) : Expr → List UInt8
  | .read i => pushLocal i dst
  | .lit x => pushLiteral x dst
  | .bin op l r => l.bytes dst ++ r.bytes (dst+1) ++ block op dst

def steps : Expr → Nat
  | .read _ | .lit _ => 2
  | .bin _ l r => l.steps + r.steps + 4

def peak (dst : Nat) : Expr → Nat
  | .read _ | .lit _ => dst + 1
  | .bin _ l r => max (max (l.peak dst) (r.peak (dst+1))) (dst+2)

def accepts (types : Native.Stack) (n dst : Nat) : Expr → Bool
  | .read i =>
    (match types[i]? with | some .i64 => true | _ => false) &&
    dst < n && 8*(dst+1) < 2^31 &&
    checkFill ((pushLocal i dst).map UInt8.toBitVec) 0 dst (.localWord i)
  | .lit x =>
    dst < n && 8*(dst+1) < 2^31 &&
    checkFill ((pushLiteral x dst).map UInt8.toBitVec) 0 dst (.literal x)
  | .bin op l r =>
    l.accepts types n dst && r.accepts types n (dst+1) &&
    dst+1 < n && verified op dst

end Expr
end LeanExe.X86.Slot

namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Slot

def readArg (d : Bits 64) : Instr :=
  .move (.mov .b64 (.reg (.low .rax) (.mem ⟨.ds, .regs (some .rsi) none, d, .b64⟩)))

def checkArg (i : Nat) : Bool :=
  let code := (argumentBytes i).map UInt8.toBitVec
  matchesOp code 0 7 (readArg (disp i)) && matchesOp code 7 8 (store (disp i))

def normalBytes (i : Nat) : List UInt8 :=
  resultBytes i ++ [0x31,0xc0,0xe9,20,0,0,0]

def checkResult (i : Nat) : Bool :=
  matchesOp ((normalBytes i).map UInt8.toBitVec) 0 8 (load .rax (disp i))

end LeanExe.X86.Copy
