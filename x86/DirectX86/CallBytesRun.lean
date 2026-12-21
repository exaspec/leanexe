module

public import DirectX86.InvokeRange
public import DirectX86.MappedStore
public import DirectX86.NearCall

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

open Execution

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {X : Setting} {base : Nat} {r : IntRegs} {w : MachineView} {old sp : U64}

theorem vectorMove (i : Nat) :
    SetsKeepingDF (Link.loadVector i) .rsi (fun g => addr (g.get .rsp) i) := by
  rintro s u x Q k r o rfl
  refine .bind (.done rfl (.bind (.done (a := addr (r.gpr.get .rsp) i) (r' := r) ?_ ?_)))
  · change (.ret (Bits.zext 64 (r.gpr.get .rsp + 0#64 + disp i), r) : Prog _) = _
    simp [Bits.zext, addr]
  · exact ⟨rfl, _, rfl, k _ rfl⟩

theorem copyReg (d g : Gpr) :
    SetsKeepingDF (_root_.X86.Demo.mov d g) d (fun t => t.get g) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl⟩

theorem CallBytes.launch (ops : CallBytes im p first target exit)
    (rip : r.rip = pc base p) (low : base + (text im).length < 2^47)
    (code : PointsTo w.kernel.space X.footprint w.mem .execute base (text im))
    (rsp : r.gpr.get .rsp = sp+8) (align : sp.toNat % 8 = 0) (small : sp.toNat < 2^47)
    (held : Execution.word X w sp.toNat old) :
    Reaches X (fun b u => b.rip = pc base target ∧
      b.gpr = ((r.gpr.set .rdi (r.gpr.get .r12)).set .rsi
        (addr (r.gpr.get .rsp) first)).set .rsp sp ∧ b.flags.df = r.flags.df ∧
      u = putBytes w sp.toNat (pc base (p+16)).toBytes) 3 r w := by
  have bound := ops.entry
  have valid : (pc base (p+16) + (pc base target - pc base (p+16))).toNat < 2^47 := by
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
    rw [text_size] at low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step code low ops.mov rip fun _ _ _ _ _ => copyReg _ _ _ _ _ _ fun f df => ?_
  refine Slot.step code low ops.vector rfl fun _ _ _ _ _ => vectorMove _ _ _ _ _ fun g dg => ?_
  refine Slot.step code low (ops.call base) rfl fun _ _ _ plain restart =>
    Runtime.nearCall plain restart align small ?_ (held _ (.inr rfl)) rfl valid ?_
  · simp [IntRegs.set,Table.get_set,rsp]
  rw [Reaches]
  refine ⟨?_,?_,dg.trans df,rfl⟩
  · dsimp only
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  · simp [IntRegs.set,Table.get_set]

theorem CallBytes.status (ops : CallBytes im p first target exit)
    (rip : r.rip = pc base (p+16)) (low : base + (text im).length < 2^47)
    (code : PointsTo w.kernel.space X.footprint w.mem .execute base (text im))
    {status : UInt32} (value : (r.gpr.get .rax).setWidth 32 = status.toBitVec) :
    Reaches X (fun b u => b.rip = pc base (if status = 0 then p+24 else exit) ∧
      b.gpr = r.gpr ∧ b.flags.df = r.flags.df ∧ u = w) 2 r w := by
  have bound := ops.refund
  have valid : (pc base (p+24) + (pc base exit - pc base (p+24))).toNat < 2^47 := by
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
    rw [text_size] at low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step code low ops.test rip fun _ _ _ _ _ => GPR.test32 .rax ?_
  intro f z df
  have zero : f.zf = true ↔ status = 0 := by
    simp only [GPR.low, value] at z
    rw [z,beq_iff_eq]
    exact ⟨fun e => congrArg UInt32.ofBitVec e, fun e => congrArg UInt32.toBitVec e⟩
  refine Slot.step code low (ops.branch base) rfl fun _ _ _ _ _ =>
    .jcc valid (fun yes => ?_) fun no => ?_
  · have nz : status ≠ 0 := fun e => by
      change (!f.zf) = true at yes
      simp [zero.mpr e] at yes
    rw [Reaches,ite_eq_right nz]
    exact ⟨by dsimp only; rw [BitVec.add_comm,BitVec.sub_add_cancel],rfl,df,rfl⟩
  · change (!f.zf) = false at no
    rw [Reaches,ite_eq_left (zero.mp (by simpa using no))]
    exact ⟨rfl,rfl,df,rfl⟩

#print axioms CallBytes.launch
#print axioms CallBytes.status

end LeanExe.X86.Native.Interval
