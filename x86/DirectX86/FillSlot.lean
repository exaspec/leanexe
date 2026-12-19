module

public import DirectX86.Outside

/-! One local read or constant followed by a store to the operand stack. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

inductive Input
  | localWord (i : Nat)
  | literal (x : UInt64)

def Input.instr : Input → Instr
  | .localWord i => load .rax (disp i)
  | .literal x => movImm .rax x.toBitVec

def Input.value (ws : Words) : Input → UInt64
  | .localWord i => ws i
  | .literal x => x

def Input.width : Input → Nat
  | .localWord _ => 8
  | .literal _ => 10

def Input.valid (n : Nat) : Input → Prop
  | .localWord i => i < n
  | .literal _ => True

def checkFill (code : List Byte) (off dst : Nat) (arg : Input) : Bool :=
  matchesOp code off arg.width arg.instr &&
    matchesOp code (off+arg.width) 8 (store (disp dst))

variable {X : Setting} {start n off dst : Nat} {code : List Byte} {sp : U64} {ws : Words}
  {a : IntRegs} {v : MachineView} {arg : Input}

theorem readInput (h : Cells X start code sp n ws v) (valid : arg.valid n)
    (rsp : a.gpr.get .rsp = sp) {onFault env} {saved : Regs}
    (plain : Plain saved.user)
    (restarts : (WpEnv.mk X.config v.kernel.space X.footprint onFault env).Restarts
      ⟨saved, v.mem, false⟩) {Q : IntRegs → Contents → Prop}
    (k : ∀ f, Q {a.set .rax (arg.value ws).toBitVec with flags := f} v.mem) :
    (WpEnv.mk X.config v.kernel.space X.footprint onFault env).Computes
      arg.instr a ⟨saved, v.mem, false⟩ Q := by
  cases arg with
  | localWord i =>
    change i < n at valid
    have limits := h.limits valid
    exact loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) limits.1 limits.2
      (h.data i valid _ (.inl rfl)) (k _)
  | literal x => exact Sets.movImm _ _ _ _ k

def At (X : Setting) (start : Nat) (code : List Byte) (sp : U64)
    (n : Nat) (ws : Words) (off : Nat) (a : IntRegs) (v : MachineView) : Prop :=
  a.rip = pc start off ∧ a.gpr.get .rsp = sp ∧ Cells X start code sp n ws v

theorem fillFramed (h : At X start code sp n ws off a v) (valid : arg.valid n) (lt : dst < n)
    (ok : checkFill code off dst arg = true) :
    Reaches X (fun b w => At X start code sp n (put ws dst (arg.value ws)) (off+arg.width+8) b w ∧
      Keeps a b ∧ Outside X sp n v w) 2 a v := by
  obtain ⟨rip, rsp, cells⟩ := h
  simp only [checkFill, Bool.and_eq_true] at ok
  obtain ⟨read, write⟩ := ok
  refine step cells.text cells.low read rip fun _ _ _ plain restarts =>
    readInput (a := {a with rip := pc start (off+arg.width)}) cells valid rsp plain restarts fun flags => ?_
  obtain ⟨align, low⟩ := cells.limits lt
  refine step cells.text cells.low write rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws dst).toBitVec) plain restarts ?_ align low (cells.data dst lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.update lt (arg.value ws)
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.outside lt (arg.value ws)

theorem fill (h : At X start code sp n ws off a v) (valid : arg.valid n) (lt : dst < n)
    (ok : checkFill code off dst arg = true) :
    Reaches X (At X start code sp n (put ws dst (arg.value ws)) (off+arg.width+8)) 2 a v := by
  exact (fillFramed h valid lt ok).mono fun _ _ out => out.1

#print axioms fillFramed
#print axioms fill

end LeanExe.X86.Slot
