module

public import DirectX86.Interval
public import DirectX86.FrameAdjust

/-! Instruction semantics for the short argument and result copies. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def writeResult : Instr :=
  .move (.mov .b64 (.mem ⟨.ds, .regs (some .r13) none, 0, .b64⟩ (.reg (.low .rax))))

def clear : Instr := X86.User.alu .xor .b32 .rax .rax

def jumpExit : Instr := .branch (.jmp .b64 20)

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {p d value : U64}

theorem read (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atArg : a.gpr.get .rsi + d = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat value.toBytes)
    (k : Q (a.set .rax value) x.mem) :
    s.Computes (readArg d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := p) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .rsi + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atArg
  · exact loadData plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

theorem write (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atResult : a.gpr.get .r13 = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat value.toBytes)
    (k : Q a (s.space.store x.mem p.toNat (a.gpr.get .rax).toBytes)) :
    s.Computes writeResult a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (a := p) (r' := r) ?_ ?_))))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .r13 + 0#64 + 0#64)), r) : Prog _) = _
    rw [BitVec.add_zero, BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atResult
  have span : Span p 8 := ⟨by omega, by omega⟩
  have flat (seg : Seg) (base : Segmentation.longModeBase r seg = 0#64) :
      Sem.locate seg p 8 .write s.env r = Sem.locatePages p 8 .write s.env r :=
    bind_done (o.linearAligned (.flat base span) span) rfl
  have storeData {val : U64} {P : Unit → Regs → InstrState → Prop}
      (post : P () r { x with mem := s.space.store x.mem p.toNat val.toBytes }) :
      s.Runs (Sem.locate .ds p 8 .write) r x fun loc r y => s.Runs (Sem.store loc val) r y P := by
    have same := Runs.storeSlot (v := val) (Q := P) plain restarts aligned low o held rfl post
    unfold WpEnv.Runs at same
    rw [← (flat .ds rfl).trans (flat .ss rfl).symm] at same
    exact same
  exact storeData ⟨rfl, _, rfl, k⟩

theorem clearDF : Native.SetsKeepingDF clear .rax (fun _ => 0) := by
  have raw : Native.SetsKeepingDF clear .rax (fun t =>
      Bits.zext 64 (Bits.zext 32 (t.get .rax) ^^^ Bits.zext 32 (t.get .rax))) := by
    rintro _ _ _ _ k r _ rfl
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, k _ ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩
      rfl
  simpa [Bits.zext] using raw

theorem clearStatus : Sets clear .rax (fun _ => 0) :=
  fun _ _ _ _ k => clearDF _ _ _ _ fun f _ => k f

theorem skipFaults (low : (a.rip + 20).toNat < 2 ^ 47)
    (k : Q { a with rip := a.rip + 20 } x.mem) :
    s.Computes jumpExit a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .jump (target := r.rip + 20) o low ⟨rfl, _, rfl, k⟩

#print axioms read
#print axioms write
#print axioms clearStatus
#print axioms skipFaults

end LeanExe.X86.Copy
