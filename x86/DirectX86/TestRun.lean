module

public import DirectX86.BranchRun

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst k steps next : Nat} {ws us vs : Words}
variable {base : Nat} {s t : Stack} {x : UInt32}

theorem branchZero (edge : Relative z im p [0x0f,0x84] l)
    (atLabel : z.labels[l]? = some (some q)) {X : Setting} {u : MachineView} {r : IntRegs}
    (rip : r.rip = pc base p) (low : base + (text im).length < 2^47)
    (code : PointsTo u.kernel.space X.footprint u.mem .execute base (text im))
    (flag : r.flags.zf = (x == 0)) :
    Reaches X (fun b w => b.rip = pc base (if x = 0 then q else p+6) ∧
      b.gpr = r.gpr ∧ b.flags = r.flags ∧ w = u) 1 r u := by
  have bound := edge.bound atLabel
  have enc := edge.branch .equal atLabel base
  have dest : (pc base (p+6) + (pc base q - pc base (p+6))).toNat < 2^47 := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step code low enc rip fun _ _ _ _ _ => .jcc dest (fun yes => ?_) fun no => ?_
  · have zero : x = 0 := beq_iff_eq.mp (flag.symm.trans yes)
    rw [Reaches, ite_eq_left zero]
    exact ⟨by dsimp only; rw [BitVec.add_comm, BitVec.sub_add_cancel],rfl,rfl,rfl⟩
  · have nz : x ≠ 0 := by
      rintro rfl
      have := flag.symm.trans no
      contradiction
    rw [Reaches, ite_eq_right nz]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem Seen.test (h : Seen v (Native.exitIfZero v.frame base s l) a t b)
    (room : v.slots ≤ n) (atLabel : v.labels.labels[l]? = some (some q))
    (value : Represents (ws (v.frame.locals.length+t.length)).toBitVec (.i32 x)) :
    s = .i32 :: t ∧ base ≤ t.length ∧
      Travel v.image n a.code.size (if x = 0 then q else b.code.size) ws ws 3 := by
  obtain ⟨eq,level,_,_,load,test,edge⟩ := h.exitIfZero
  obtain ⟨lt,read,first⟩ := load.loadA
  obtain ⟨testBytes,second⟩ := test.raw
  change Seen v (Native.rel [0x0f,0x84] l) _ () _ at edge
  obtain ⟨br,last⟩ := edge.rel
  have testEnc := testBytes.matches (op := Loop.test) (by decide +kernel)
  rw [first] at testEnc second
  rw [second] at br last
  rw [last]
  refine ⟨eq,level,?_⟩
  intro X start sp r w pcAt
  obtain ⟨rip,rsp,cells⟩ := pcAt
  have fit := Nat.lt_of_lt_of_le lt room
  obtain ⟨al,low⟩ := cells.limits fit
  refine Slot.step cells.text cells.low read rip fun _ _ _ plain restart =>
    loadWord (value := (ws _).toBitVec) plain restart (by rw [rsp]; rfl) al low
      (cells.data _ fit _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low testEnc rfl fun _ _ _ _ _ => GPR.test32 .rax ?_
  intro f z df
  change BitVec.setWidth 32 _ = x.toBitVec at value
  have flag : f.zf = (x == 0) := by
    simp only [GPR.low, IntRegs.set, Table.get_set_self, value] at z
    rw [z, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => congrArg UInt32.ofBitVec e, fun e => congrArg UInt32.toBitVec e⟩
  refine (branchZero br atLabel rfl cells.low cells.text flag).mono ?_
  rintro u y ⟨atPC,regs,flags,eqw⟩
  subst y
  refine ⟨⟨atPC,?_,cells⟩,?_,flags ▸ df,.refl⟩
  · simp [regs,IntRegs.set,Table.get_set,rsp]
  · intro g ne _
    simp [regs,IntRegs.set,Table.get_set,ne]

#print axioms Seen.test

end LeanExe.X86.Native.Interval
