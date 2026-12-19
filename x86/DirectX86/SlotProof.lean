module

public import DirectX86.SlotOps
public import Interpreter.Wasm.Semantics

/-! A four-instruction rule for the general operand-stack lowering of
word arithmetic. The two operands reside at adjacent addresses. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def source : BinOp → Wasm.Instruction
  | .add => .addI64
  | .sub => .subI64
  | .mul => .mulI64
  | .and => .andI64
  | .or => .orI64
  | .xor => .xorI64

def result (op : BinOp) (lhs rhs : UInt64) : UInt64 :=
  (op.eval (.ofBitVec lhs.toBitVec) (.ofBitVec rhs.toBitVec)).toUInt64

theorem source_step (op : BinOp) (lhs rhs : UInt64) {α} (fuel : Nat) (m : Wasm.Module)
    (st : Wasm.Store α) (env : Wasm.HostEnv α) (ps ls rest : List Wasm.Value) :
    Wasm.execOne (fuel+1) m st ⟨ps, ls, .i64 rhs :: .i64 lhs :: rest⟩ (source op) env =
      .Fallthrough st ⟨ps, ls, .i64 (result op lhs rhs) :: rest⟩ := by
  cases op <;> simp only [source, Wasm.execOne.eq_def] <;> rfl

def disp (slot : Nat) : U64 := Bits.ofNat 64 (8 * slot)

def check (op : BinOp) (slot : Nat) (bytes : List Byte) : Bool :=
  let len := (assemble [op.instr .rax .rcx]).length
  bytes.length == 16 + len + 8 &&
    matchesOp bytes 0 8 (load .rax (disp slot)) &&
    matchesOp bytes 8 8 (load .rcx (disp (slot+1))) &&
    matchesOp bytes 16 len (op.instr .rax .rcx) &&
    matchesOp bytes (16+len) 8 (store (disp slot))

def Outcome (y rhs : UInt64) (start len : Nat) (addr : U64)
    (a : IntRegs) (v : MachineView) (b : IntRegs) (w : MachineView) : Prop :=
  b.rip = pc start len ∧
  b.gpr = ((a.gpr.set .rax y.toBitVec).set .rcx rhs.toBitVec) ∧
  w = {v with mem := v.kernel.space.store v.mem addr.toNat (Bits.toBytes y.toBitVec)}

def Computes (slot : Nat) (bytes : List Byte) (lhs rhs y : UInt64) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat),
    let p := a.gpr.get .rsp + disp slot
    let q := a.gpr.get .rsp + disp (slot+1)
    a.rip = pc start 0 → start + bytes.length < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .execute start bytes →
    p.toNat % 8 = 0 → q.toNat = p.toNat + 8 → q.toNat < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .read p.toNat (Bits.toBytes lhs.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .write p.toNat (Bits.toBytes lhs.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .read q.toNat (Bits.toBytes rhs.toBitVec) →
    Reaches X (Outcome y rhs start bytes.length p a v) 4 a v

theorem computes {op : BinOp} {slot : Nat} {bytes : List Byte}
    (ok : check op slot bytes = true) (lhs rhs : UInt64) :
    Computes slot bytes lhs rhs (result op lhs rhs) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨length, left⟩, right⟩, alu⟩, save⟩ := ok
  intro X v a start p q rip low code aligned adjacent fits x writable y
  refine step code low left rip fun _ _ _ plain restarts =>
    loadWord (addr := p) (value := lhs.toBitVec) plain restarts rfl aligned (by omega) x ?_
  refine step code low right rfl fun _ _ _ plain restarts =>
    loadWord (value := rhs.toBitVec) plain restarts (addr := q) ?_ (by omega) fits y ?_
  · simp [q, IntRegs.set, Table.get_set]
  refine step code low alu rfl fun _ _ _ _ _ => binary op _ _ _ _ fun _ => ?_
  refine step code low save rfl fun _ _ _ plain restarts =>
    storeWord (value := lhs.toBitVec) plain restarts (addr := p) ?_ aligned (by omega) writable ?_
  · simp [p, IntRegs.set, Table.get_set]
  rw [Reaches]
  unfold Outcome
  simp [IntRegs.set, Table.get_set, length, result]
  apply Table.ext
  intro i
  by_cases h : i = .rax <;> simp [Table.get_set, h]

#print axioms source_step
#print axioms computes

end LeanExe.X86.Slot
