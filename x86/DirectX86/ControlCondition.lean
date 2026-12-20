module

public import DirectX86.GuardCalc

/-! Check a unary i64 zero test or a binary comparison at its native PC.
The comparison determines the operand count and the fallthrough PC. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

inductive Condition where
  | zero
  | binary (rel : Relation)

namespace Condition

def op : Condition → Instruction
  | .zero => .eqzI64
  | .binary r => r.op

def read (i : Instruction) : Option { c : Condition // i = c.op } :=
  match i with
  | .eqzI64 => some ⟨.zero, rfl⟩
  | other => (Relation.read other).map fun p => ⟨.binary p.val, p.property⟩

def height : Condition → Nat | .zero => 1 | .binary _ => 2
def lastSlot : Condition → Nat | .zero => 0 | .binary _ => 1
def size : Condition → Nat | .zero => 25 | .binary _ => 33
def steps : Condition → Nat | .zero => 5 | .binary _ => 6

def test (pred : Condition) (a b : UInt64) : UInt32 :=
  match pred with
  | .zero => if a = 0 then 1 else 0
  | .binary r => r.test a b

def changed (pred : Condition) (ws : Words) (i : Nat) :=
  put ws i (pred.test (ws i) (ws (i+1))).toUInt64

def test64 : Instr := .arithmetic (.test .b64 (.reg (.low .rax)) (.reg (.low .rax)))

def check (pred : Condition) (bytes : List Byte) (pos i : Nat) : Bool :=
  match pred with
  | .binary r => compareOK bytes pos i r
  | .zero =>
    matchesOp bytes pos 8 (load .rax (disp i)) &&
    matchesOp bytes (pos+8) 3 test64 &&
    matchesOp bytes (pos+11) 3 (flagFor .eq) &&
    matchesOp bytes (pos+14) 3 widen &&
    matchesOp bytes (pos+17) 8 (store (disp i))

private theorem testWord {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : ∀ f : Flags, f.zf = (a.gpr.get .rax == 0#64) → Q {a with flags := f} x.mem) :
    s.Computes test64 a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := (intRegs r.user).gpr.get .rax)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl⟩⟩

private theorem isZero (x y : UInt64) (f : Flags) (eq : f.zf = (x.toBitVec == 0#64)) :
    extendAL (Bits.splice x.toBitVec 0 (Bits.ofBool 8 (Relation.eq.cond.holds f))) =
      (zero.test x y).toUInt64.toBitVec := by
  have correct := Relation.correct .eq x 0 f
  change extendAL (Bits.splice _ 0 (Bits.ofBool 8 f.zf)) = _
  change extendAL (Bits.splice _ 0 (Bits.ofBool 8 ((x.toBitVec - 0#64) == 0#64))) = _ at correct
  rw [BitVec.sub_zero] at correct
  rw [eq]
  exact correct

theorem run {X : Setting} {start n i pos : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words} {pred : Condition}
    (h : At X start code sp n ws pos r v) (room : i+pred.lastSlot < n)
    (ok : pred.check code pos i = true) :
    Reaches X (fun b w => At X start code sp n (pred.changed ws i) (pos+pred.size) b w ∧
      Keeps r b ∧ Outside X sp n v w) pred.steps r v := by
  cases pred with
  | binary rel => exact compareBy rel h room ok
  | zero =>
    obtain ⟨rip, rsp, cells⟩ := h
    have lt : i < n := room
    obtain ⟨al, low⟩ := cells.limits lt
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
    change Reaches X _ 5 r v
    refine Slot.step cells.text cells.low a rip fun _ _ _ plain restarts =>
      loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
        (cells.data i lt _ (.inl rfl)) ?_
    refine Slot.step cells.text cells.low b rfl fun _ _ _ _ _ => testWord ?_
    intro f flag
    simp only [IntRegs.set, Table.get_set] at flag
    refine Slot.step cells.text cells.low c rfl fun _ _ _ _ _ => setFor ?_
    refine Slot.step cells.text cells.low d rfl fun _ _ _ _ _ => extend ?_
    refine Slot.step cells.text cells.low e rfl fun _ _ _ plain restarts =>
      storeWord (value := (ws i).toBitVec) plain restarts ?_ al low (cells.data i lt _ (.inr rfl)) ?_
    · simp [addr, IntRegs.set, Table.get_set, rsp]
    rw [Reaches]
    refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · simp [IntRegs.set, Table.get_set, rsp]
    · simpa [IntRegs.set, Table.get_set, isZero (ws i) (ws (i+1)) f flag, changed, updated]
        using cells.update lt (zero.test (ws i) (ws (i+1))).toUInt64
    · intro g ne _
      simp [IntRegs.set, Table.get_set, ne]
    · simpa [IntRegs.set, Table.get_set, isZero (ws i) (ws (i+1)) f flag, updated]
        using cells.outside lt (zero.test (ws i) (ws (i+1))).toUInt64

#print axioms run

end Condition
end LeanExe.X86.Native.Control
