module

public import DirectX86.WordCount

@[expose] public section

namespace LeanExe.X86.Execution.Bulk
open _root_.X86 X86.User X86.Insn X86.User.WpEnv X86.Demo Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {X : Setting} {im : Native.Image} {base p i j n len m k : Nat}
    {ws arr : Words} {src dst : U64} {a b : IntRegs} {v w : MachineView}
    {x : UInt64}

def pull : List UInt8 := [0x48,0x8b,0x06, 0x48,0x83,0xc6,8]

structure Iteration (im : Native.Image) (p skip : Nat) : Prop where
  store : matchesOp (text im) (p+skip) 3 writeA = true
  bumpDst : matchesOp (text im) (p+skip+3) 4 (GPR.aluImm .add .rdi 8) = true
  dec : matchesOp (text im) (p+skip+7) 2 decrement = true
  jnz : matchesOp (text im) (p+skip+9) 2
    (.branch (.jcc .notEqual .b64 (-BitVec.ofNat 64 (skip+11)))) = true

theorem iteration {d : UInt8} (code : Slice im (p+k) (nextWord d))
    (mode : (k = 0 ∧ d = 0xf5) ∨ (k = 7 ∧ d = 0xee)) : Iteration im p k := by
  obtain ⟨store,t⟩ := Slice.split (xs := [0x48,0x89,0x07])
    (ys := [0x48,0x83,0xc7,8,0xff,0xc9,0x75,d]) code
  obtain ⟨add,t⟩ := Slice.split (xs := [0x48,0x83,0xc7,8]) (ys := [0xff,0xc9,0x75,d]) t
  obtain ⟨dec,rel⟩ := Slice.split (xs := [0xff,0xc9]) (ys := [0x75,d]) t
  refine ⟨store.matches (by decide +kernel),add.matches (by decide +kernel),
    dec.matches (by decide +kernel),rel.matches ?_⟩
  rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem pullStep (code : Slice im p pull) (rip : a.rip = pc base p)
    (data : Cells X base (text im) src m arr v)
    (ptr : a.gpr.get .rsi = addr src i) (lt : i < m) :
    Reaches X (fun b w => b.rip = pc base (p+7) ∧ w = v ∧ b.flags.df = a.flags.df ∧
      b.gpr = (a.gpr.set .rax (arr i).toBitVec).set .rsi (addr src (i+1))) 2 a v := by
  obtain ⟨load,add⟩ := Slice.split (xs := [0x48,0x8b,0x06]) (ys := [0x48,0x83,0xc6,8]) code
  have read := load.matches (op := Copy.readArg 0) (by decide +kernel)
  have step := add.matches (op := GPR.aluImm .add .rsi 8) (by decide +kernel)
  obtain ⟨al,lo⟩ := data.limits lt
  refine Slot.step data.text data.low read rip fun _ _ _ plain restart =>
    Copy.read (value := (arr i).toBitVec) plain restart (by rw [ptr]; exact BitVec.add_zero _)
      al lo (data.data i lt _ (.inl rfl)) ?_
  refine Slot.step data.text data.low step rfl fun _ _ _ _ _ => bump .rsi _ _ _ _ fun _ df => ?_
  rw [Reaches]
  refine ⟨rfl,rfl,df,?_⟩
  simp [IntRegs.set,Table.get_set,ptr,next]

theorem back (base p k : Nat) :
    pc base (p+k+11) + -BitVec.ofNat 64 (k+11) = pc base p := by
  rw [show p+k+11 = p+(k+11) by omega,pc,pc,Bits.ofNat,Bits.ofNat,
    ← Nat.add_assoc base,BitVec.ofNat_add,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]

#print axioms iteration
#print axioms pullStep
#print axioms back

end LeanExe.X86.Execution.Bulk
