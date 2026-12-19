module

public import DirectX86.Dispatch

/-! Instruction rules for the stack translation. The assembler always
uses a signed 32-bit displacement from RSP, even at offset zero. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo

namespace LeanExe.X86.Slot

def load (g : Gpr) (d : U64) : Instr :=
  .move (.mov .b64 (.reg (.low g) (.mem ⟨.ss, .regs (some .rsp) none, d, .b64⟩)))

def store (d : U64) : Instr :=
  .move (.mov .b64 (.mem ⟨.ss, .regs (some .rsp) none, d, .b64⟩ (.reg (.low .rax))))

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
  {addr value d : U64} {g : Gpr}

theorem loadWord (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atSlot : a.gpr.get .rsp + d = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read addr.toNat value.toBytes)
    (k : Q (a.set g value) x.mem) :
    s.Computes (load g d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := addr) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .rsp + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atSlot
  · exact .loadSlot plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

theorem storeWord (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atSlot : a.gpr.get .rsp + d = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write addr.toNat value.toBytes)
    (k : Q a (s.space.store x.mem addr.toNat (a.gpr.get .rax).toBytes)) :
    s.Computes (store d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (a := addr) (r' := r) ?_ ?_))))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .rsp + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atSlot
  · exact .storeSlot plain restarts aligned low o held rfl ⟨rfl, _, rfl, k⟩

theorem binary (op : BinOp) :
    Sets (op.instr .rax .rcx) .rax (fun g =>
      (op.eval (.ofBitVec (g.get .rax)) (.ofBitVec (g.get .rcx))).toBitVec) := by
  cases op
  case mul => exact .imul
  all_goals exact .alu _

#print axioms loadWord
#print axioms storeWord
#print axioms binary

open LeanExe.X86.Dispatch

/-- Use any portable encoding. The shortest encoding may omit the
displacement or use a signed byte. The stack emitter always uses disp32. -/
def matchesOp (code : List Byte) (off len : Nat) (i : Instr) : Bool :=
  off + len ≤ code.length &&
    (portableEncodings (Encode.baseline .long64 []) i).contains ((code.drop off).take len)

theorem step {X : Setting} {v : MachineView} {start off len n : Nat} {code : List Byte}
    {i : Instr} {post : IntRegs → MachineView → Prop}
    (held : PointsTo v.kernel.space X.footprint v.mem .execute start code)
    (low : start + code.length < 2 ^ 47) (enc : matchesOp code off len i = true)
    (rip : a.rip = pc start off)
    (k : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i { a with rip := pc start (off + len) } ⟨saved, v.mem, false⟩ fun b m =>
        Reaches X post n b { v with mem := m }) :
    Reaches X post (n+1) a v := by
  simp only [matchesOp, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at enc
  have decodes cpu : Decodes cpu ((code.drop off).take len) i :=
    fun _ => portableEncodingsDecode _ _ _ _ (Encode.extends_baseline rfl) enc.2
  refine ⟨_, _, _, .inCode held off len rip enc.1 low decodes (fun _ _ _ => rfl), ?_⟩
  rw [Nat.add_assoc]
  exact k

example : matchesOp [0x48,0x8b,0x84,0x24,0,0,0,0] 0 8 (load .rax 0) = true := by
  decide +kernel

end LeanExe.X86.Slot
