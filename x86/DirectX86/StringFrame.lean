module

public import DirectX86.StringSlots

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 X86.User X86.Demo Dispatch Slot Native Native.Interval Sim

set_option maxRecDepth 12000

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st : Wasm.Store α} {i n stop size debit p : Nat}
    {ws : Words} {args vs : List Wasm.Value} {x y : Machine}
    {F : Allocation m im X s h x size debit stop}

theorem Allocation.small (F : Allocation m im X s h x size debit stop) : size < 2^31 := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.accounts
  have := frame.bounded
  omega

theorem InFrame.readInputs (r : InFrame F st ws p y)
    (bytes : Slice im p ([0xb9] ++ Native.word args.length ++ [0xf3,0x48,0xa5]))
    (src : y.a.gpr.get .rsi = s.vector) (dst : y.a.gpr.get .rdi = F.layout.bp)
    (inputs : VectorAt X y.v s.vector args) (pos : 0 < args.length)
    (limit : args.length ≤ s.count) (fit : args.length ≤ size/8) :
    ∃ us, AtWords us 0 args ∧ Quiet X y fun z =>
      InFrame F st us (p+8) z ∧ z.a.gpr.get .rdi = addr F.layout.bp args.length := by
  have small : args.length < 2^32 := by have := F.small; omega
  obtain ⟨arr,vec⟩ := r.1.backing.arguments
  have reps := vector_words vec inputs limit
  obtain ⟨head,loop⟩ := bytes.split
  refine ⟨_,reps.placed (ws := ws),Quiet.after (r.copyCount head small) ?_⟩
  rintro b w ⟨atPC,rfl,regs⟩
  refine (Memory.String.copyWords (z := ⟨b,y.v,y.f⟩) loop r.1.cells (vec (by omega))
    (F.apart (by omega)).symm
    atPC.2 atPC.1.df (by simp [regs,Table.get_set,src]) (by simp [regs,Table.get_set,dst])
    (by simp [regs,Table.get_set]) pos small limit fit).thenDo ?_
  rintro ⟨c,u,f⟩ ⟨rip,di,keep,df,fp,cells,outside⟩
  change f = y.f at fp
  subst f
  exact .same ⟨atPC.afterFill rip keep df cells outside,di⟩

theorem InFrame.zeroLocals (r : InFrame F st ws p y)
    (bytes : Slice im p ([0x31,0xc0,0xb9] ++ Native.word n ++ [0xf3,0x48,0xab]))
    (dst : y.a.gpr.get .rdi = addr F.layout.bp i)
    (pos : 0 < n) (room : i+n ≤ size/8) :
    Quiet X y (InFrame F st (zeroed ws i n) (p+10)) := by
  have small : n < 2^32 := by have := F.small; omega
  obtain ⟨head,loop⟩ := bytes.split
  obtain ⟨clear,count⟩ := Slice.split (xs := [0x31,0xc0])
    (ys := [0xb9] ++ Native.word n) head
  refine Quiet.after (r.zeroA clear) ?_
  rintro b w ⟨atPC,rfl,z,di⟩
  refine Quiet.after (atPC.copyCount count small) ?_
  rintro c u ⟨here,rfl,regs⟩
  refine (Memory.String.zeroWords (z := ⟨c,y.v,y.f⟩) loop r.1.cells here.2 here.1.df
    (by simp [regs,Table.get_set,di,dst]) (by simp [regs,Table.get_set,z])
    (by simp [regs,Table.get_set]) pos small room).thenDo ?_
  rintro ⟨d,v,f⟩ ⟨rip,keep,df,fp,cells,outside⟩
  change f = y.f at fp
  subst f
  exact .same (here.afterFill rip keep df cells outside)

theorem InFrame.writeOutputs (r : InFrame F st ws p y)
    (bytes : Slice im p ([0x4c,0x89,0xef,0x48,0x8d,0xb4,0x24] ++ Native.word (8*i) ++
      [0xb9] ++ Native.word vs.length ++ [0xf3,0x48,0xa5]))
    (vals : ExactWords ws i vs)
    (pos : 0 < vs.length) (limit : vs.length ≤ s.count) (fit : i+vs.length ≤ size/8) :
    Quiet X y fun z => InFrame F st ws (p+19) z ∧ ExactVector X z.v s vs := by
  have := F.small
  have small : vs.length < 2^32 := by omega
  obtain ⟨arr,dest⟩ := r.1.backing.arguments
  have source := r.1.cells.vector pos fit
  have apart := F.results_apart r.1.cells pos fit limit
  obtain ⟨head,loop⟩ := bytes.split
  rw [List.append_assoc _ [0xb9]] at head
  obtain ⟨setup,count⟩ := head.split
  refine Quiet.after (r.startOutputs setup (by omega)) ?_
  rintro b w ⟨here,rfl,di,si⟩
  refine Quiet.after (here.copyCount count small) ?_
  rintro c u ⟨atPC,rfl,regs⟩
  refine (Memory.String.copyWords (z := ⟨c,y.v,y.f⟩) loop (dest (by omega)) source apart.symm atPC.2 atPC.1.df
    (by simp [regs,Table.get_set,si]) (by simp [regs,Table.get_set,di])
    (by simp [regs,Table.get_set]) pos small (Nat.le_refl _) limit).thenDo ?_
  rintro ⟨d,v,f⟩ ⟨rip,_,keep,df,fp,cells,outside⟩
  change f = y.f at fp
  subst f
  exact .same ⟨atPC.afterOutputs rip keep df outside,vals.copied limit cells⟩

#print axioms InFrame.readInputs
#print axioms InFrame.zeroLocals
#print axioms InFrame.writeOutputs

end LeanExe.X86.Execution
