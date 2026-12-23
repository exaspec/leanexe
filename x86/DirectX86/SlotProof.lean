module

public import DirectX86.SlotOps
public import Interpreter.Wasm.Semantics

/-! A four-instruction rule for the general operand-stack lowering of
word arithmetic. The two operands reside at adjacent addresses. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def result (op : BinOp) (lhs rhs : UInt64) : UInt64 :=
  (op.eval (.ofBitVec lhs.toBitVec) (.ofBitVec rhs.toBitVec)).toUInt64

theorem source_step (op : BinOp) (lhs rhs : UInt64) {α} (fuel : Nat) (m : Wasm.Module)
    (st : Wasm.Store α) (env : Wasm.HostEnv α) (ps ls rest : List Wasm.Value) :
    Wasm.execOne (fuel+1) m st ⟨ps, ls, .i64 rhs :: .i64 lhs :: rest⟩ (source op) env =
      .Fallthrough st ⟨ps, ls, .i64 (result op lhs rhs) :: rest⟩ := by
  cases op <;> simp only [source, Wasm.execOne.eq_def] <;> rfl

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

/-- Fetch both words and store the result of any register operation
with a proof that it sets RAX while preserving the other registers. -/
theorem computePair {slot len : Nat} {bytes : List Byte} {ins : Instr} {fn : U64 → U64 → U64}
    {lhs rhs out : UInt64} (length : bytes.length = 16+len+8)
    (left : matchesOp bytes 0 8 (load .rax (disp slot)) = true)
    (right : matchesOp bytes 8 8 (load .rcx (disp (slot+1))) = true)
    (alu : matchesOp bytes 16 len ins = true)
    (save : matchesOp bytes (16+len) 8 (store (disp slot)) = true)
    (sets : WpEnv.Sets ins .rax (fun t => fn (t.get .rax) (t.get .rcx)))
    (eq : fn lhs.toBitVec rhs.toBitVec = out.toBitVec) :
    Computes slot bytes lhs rhs out := by
  intro X v a start p q rip low code aligned adjacent fits x writable y
  refine step code low left rip fun _ _ _ plain restarts =>
    loadWord (addr := p) (value := lhs.toBitVec) plain restarts rfl aligned (by omega) x ?_
  refine step code low right rfl fun _ _ _ plain restarts =>
    loadWord (value := rhs.toBitVec) plain restarts (addr := q) ?_ (by omega) fits y ?_
  · simp [q, IntRegs.set, Table.get_set]
  refine step code low alu rfl fun _ _ _ _ _ => sets _ _ _ _ fun _ => ?_
  refine step code low save rfl fun _ _ _ plain restarts =>
    storeWord (value := lhs.toBitVec) plain restarts (addr := p) ?_ aligned (by omega) writable ?_
  · simp [p, IntRegs.set, Table.get_set]
  rw [Reaches]
  unfold Outcome
  simp [IntRegs.set, Table.get_set, length, eq]
  apply Table.ext
  intro i
  by_cases h : i = .rax <;> simp [Table.get_set, h]

theorem computes {op : BinOp} {slot : Nat} {bytes : List Byte}
    (ok : check op slot bytes = true) (lhs rhs : UInt64) :
    Computes slot bytes lhs rhs (result op lhs rhs) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨length, left⟩, right⟩, alu⟩, save⟩ := ok
  exact computePair (fn := fun a b => (op.eval (.ofBitVec a) (.ofBitVec b)).toBitVec)
    length left right alu save (binary op) rfl

#print axioms computePair
#print axioms source_step
#print axioms computes

end LeanExe.X86.Slot
