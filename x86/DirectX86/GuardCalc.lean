module

public import DirectX86.ControlRelation

/-! Fetch and execute the six instructions implementing a binary i64 comparison. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def flagFor (pred : Relation) : Instr :=
  .bitOps (.setcc pred.cond (.reg (.low .rax)))

theorem setFor {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {pred : Relation}
    (k : Q (a.set .rax (Bits.splice (a.gpr.get .rax) 0
      (Bits.ofBool 8 (pred.cond.holds a.flags)))) x.mem) :
    s.Computes (flagFor pred) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

def compareOK (bytes : List Byte) (pos i : Nat) (pred : Relation := .uge) : Bool :=
  matchesOp bytes pos 8 (load .rax (disp i)) &&
  matchesOp bytes (pos+8) 8 (load .rcx (disp (i+1))) &&
  matchesOp bytes (pos+16) 3 cmp &&
  matchesOp bytes (pos+19) 3 (flagFor pred) &&
  matchesOp bytes (pos+22) 3 widen &&
  matchesOp bytes (pos+25) 8 (store (disp i))

def compared (ws : Words) (i : Nat) :=
  put ws i (ge (ws i) (ws (i+1))).toUInt64

def comparedBy (ws : Words) (i : Nat) (pred : Relation) :=
  put ws i (pred.test (ws i) (ws (i+1))).toUInt64

theorem compareBy (pred : Relation) {X : Setting} {start n i pos : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words}
    (h : At X start code sp n ws pos r v) (room : i+1 < n)
    (ok : compareOK code pos i pred = true) :
    Reaches X (fun b w => At X start code sp n (comparedBy ws i pred) (pos+33) b w ∧
      Keeps r b ∧ Outside X sp n v w) 6 r v := by
  obtain ⟨rip, rsp, cells⟩ := h
  have lt : i < n := by omega
  obtain ⟨al, low⟩ := cells.limits lt
  obtain ⟨al', low'⟩ := cells.limits room
  simp only [compareOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine Slot.step cells.text cells.low a rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low b rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws (i+1)).toBitVec) plain restarts ?_ al' low'
      (cells.data (i+1) room _ (.inl rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  refine Slot.step cells.text cells.low c rfl fun _ _ _ _ _ => compare ?_
  refine Slot.step cells.text cells.low d rfl fun _ _ _ _ _ => setFor ?_
  refine Slot.step cells.text cells.low e rfl fun _ _ _ _ _ => extend ?_
  refine Slot.step cells.text cells.low f rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ al low (cells.data i lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa [IntRegs.set, Table.get_set, Relation.correct, comparedBy, updated] using
      cells.update lt (pred.test (ws i) (ws (i+1))).toUInt64
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · simpa [IntRegs.set, Table.get_set, Relation.correct, updated] using
      cells.outside lt (pred.test (ws i) (ws (i+1))).toUInt64

theorem compare_at {X : Setting} {start n i pos : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words}
    (h : At X start code sp n ws pos r v) (room : i+1 < n)
    (ok : compareOK code pos i = true) :
    Reaches X (fun b w => At X start code sp n (compared ws i) (pos+33) b w ∧
      Keeps r b ∧ Outside X sp n v w) 6 r v :=
  compareBy .uge h room ok

#print axioms compareBy
#print axioms compare_at

end LeanExe.X86.Loop
