module

public import DirectX86.FrameAdjust
public import DirectX86.LoadGuard
public import DirectX86.Wrap

/-! Instructions surrounding the comparison in a linear-memory load. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def endAt (d : U64) : Instr :=
  .move (.lea .b64 .rcx ⟨.ds, .regs (some .rax) none, d, .b64⟩)

def endPtr := endAt 8

theorem endAt_sets (d : U64) : Native.SetsKeepingDF (endAt d) .rcx (fun t => t.get .rax + d) := by
  rintro s a x Q k r o rfl
  refine .bind (.done rfl (.bind (.done (a := r.gpr.get .rax + d) (r' := r) ?_ ?_)))
  · change (.ret (Bits.zext 64 (r.gpr.get .rax + 0#64 + d), r) : Prog _) = _
    simp [Bits.zext]
  · refine ⟨rfl, _, rfl, k _ ?_⟩
    rfl

theorem endPtr_sets : Sets endPtr .rcx (fun t => t.get .rax + 8) := (endAt_sets 8).sets

def pageShift : Instr :=
  .shift (.shift .shl .b64 (.inPlace (.reg (.low .rdx))) (.imm 16) .set)

theorem pageShift_df : Native.SetsKeepingDF pageShift .rdx (fun t => t.get .rdx <<< 16) := by
  rintro s a x Q k r o rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_⟩
    rfl
  · refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩⟩
    rfl

theorem pageShift_sets : Sets pageShift .rdx (fun t => t.get .rdx <<< 16) := pageShift_df.sets

def readData (dst base : Gpr) (d : U64) : Instr :=
  .move (.mov .b64 (.reg (.low dst) (.mem ⟨.ds, .regs (some base) none, d, .b64⟩)))

def relocate : Instr :=
  .arithmetic (.alu .add .b64
    (.inPlace (.reg (.low .rax) (.mem ⟨.ds, .regs (some .r12) none, 0, .b64⟩))) .set)

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
  {p value d : U64} {dst base : Gpr}

theorem read (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atArg : a.gpr.get base + d = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat value.toBytes)
    (k : Q (a.set dst value) x.mem) :
    s.Computes (readData dst base d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := p) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get base + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atArg
  · exact loadData plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

theorem relocate_df (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atBase : a.gpr.get .r12 = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat value.toBytes)
    (k : ∀ f : Flags, f.df = a.flags.df → Q {a.set .rax (a.gpr.get .rax + value) with flags := f} x.mem) :
    s.Computes relocate a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := p) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .r12 + 0#64 + 0#64)), r) : Prog _) = _
    rw [BitVec.add_zero, BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atBase
  · refine loadData plain restarts aligned low o held ⟨rfl, _, rfl, k _ ?_⟩
    rfl

theorem relocate_addr (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atBase : a.gpr.get .r12 = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat value.toBytes)
    (k : ∀ f, Q {a.set .rax (a.gpr.get .rax + value) with flags := f} x.mem) :
    s.Computes relocate a x Q :=
  relocate_df plain restarts atBase aligned low held (fun f _ => k f)

#print axioms endPtr_sets
#print axioms pageShift_sets
#print axioms read
#print axioms relocate_addr

end LeanExe.X86.Bounds
