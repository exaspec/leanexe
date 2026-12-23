module

public import DirectX86.NearReturn
/-! Rules for the import stubs. The register-indirect jump includes the
CET tracking check. The callback load uses DS, while the word load in
Rattle's stack rules uses SS. Both segments are flat in long mode. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo

namespace LeanExe.X86.Dispatch

def imm (g : Gpr) (n : BitVec 32) : Instr := .move (.mov .b32 (.reg (.low g) (.imm n)))
def callback : Instr :=
  .move (.mov .b64 (.reg (.low .rax) (.mem ⟨.ds, .regs (some .rdi) none, 40, .b64⟩)))
def absent : Instr := .branch (.jcc .equal .b64 2)
def tailCall : Instr := .branch (.jmpIndirect .tracked .b64 (.reg (.low .rax)))

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}

theorem setImm {g : Gpr} {n : BitVec 32} (k : Q (a.set g (n.setWidth 64)) x.mem) :
    s.Computes (imm g n) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem transfer (valid : (a.gpr.get .rax).toNat < 2 ^ 47)
    (k : Q { a with rip := a.gpr.get .rax } x.mem) : s.Computes tailCall a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.jump o valid ?_)))))
  refine .bind (.done rfl (.when (fun _ => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  refine .bind (.done rfl (.when (fun _ => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  refine .bind (.done rfl (.when (fun bad => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  have off : r.tracking = false := by simp [Regs.tracking, o.enforcement, CetControl.ofBits, Bits.bit]
  exact Bool.noConfusion (off.symm.trans bad)

/-- DS and SS agree for a flat, low, aligned 64-bit read. -/
theorem loadData {r : Regs} {addr v : U64} {P : U64 → Regs → InstrState → Prop}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read addr.toNat v.toBytes) (k : P v r x) :
    s.Runs (Sem.locate .ds addr 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y P := by
  have span : Span addr 8 := ⟨by omega, by omega⟩
  have located (seg : Seg) (flat : Segmentation.longModeBase r seg = 0#64) :
      Sem.locate seg addr 8 .read s.env r = Sem.locatePages addr 8 .read s.env r :=
    bind_done (o.linearAligned (.flat flat span) span) rfl
  have equal := (located .ds rfl).trans (located .ss rfl).symm
  have same := Runs.loadSlot plain restarts aligned low o held k
  unfold WpEnv.Runs at same
  rw [← equal] at same
  exact same

theorem loadCallback {addr fn : U64}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (addrEq : a.gpr.get .rdi + 40 = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read addr.toNat fn.toBytes)
    (k : Q (a.set .rax fn) x.mem) : s.Computes callback a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := addr) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .rdi + 0#64 + 40#64)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) addrEq
  · exact loadData plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

#print axioms setImm
#print axioms transfer
#print axioms loadCallback
end LeanExe.X86.Dispatch
