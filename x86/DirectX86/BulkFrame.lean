module

public import DirectX86.CopyLoop
public import DirectX86.ShortResult

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 X86.User X86.Demo Dispatch Slot Native Native.Interval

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
    (bytes : Slice im p ([0xb9] ++ Native.word args.length ++ copyWords))
    (src : y.a.gpr.get .rsi = s.vector) (dst : y.a.gpr.get .rdi = F.layout.bp)
    (inputs : VectorAt X y.v s.vector args) (pos : 0 < args.length)
    (limit : args.length ≤ s.count) (fit : args.length ≤ size/8) :
    ∃ us, AtWords us 0 args ∧
      Reaches X (fun b w => InFrame F st us (p+23) ⟨b,w,y.f⟩ ∧
        b.gpr.get .rdi = addr F.layout.bp args.length) (6*args.length+1) y.a y.v := by
  have small : args.length < 2^32 := by have := F.small; omega
  obtain ⟨arr,vec⟩ := r.1.backing.arguments
  have reps := vector_words vec inputs limit
  obtain ⟨head,loop⟩ := bytes.split
  refine ⟨_,reps.placed (ws := ws),(r.copyCount head small).bind ?_⟩
  rintro b w ⟨atPC,rfl,regs⟩
  refine (Bulk.copy loop r.1.cells (vec (by omega)) (F.apart (by omega)) atPC.2
    (by simp [regs,Table.get_set,src]) (by simp [regs,Table.get_set,dst])
    (by simp [regs,Table.get_set]) pos small limit fit).mono ?_
  rintro c u ⟨rip,di,keep,df,cells,outside⟩
  exact ⟨atPC.afterFill rip keep df cells outside,di⟩

theorem InFrame.zeroLocals (r : InFrame F st ws p y)
    (bytes : Slice im p ([0x31,0xc0,0xb9] ++ Native.word n ++ zeroWords))
    (dst : y.a.gpr.get .rdi = addr F.layout.bp i)
    (pos : 0 < n) (room : i+n ≤ size/8) :
    Reaches X (fun b w => InFrame F st (zeroed ws i n) (p+18) ⟨b,w,y.f⟩)
      (4*n+1+1) y.a y.v := by
  cases n with
  | zero => omega
  | succ n =>
    have small : n+1 < 2^32 := by have := F.small; omega
    obtain ⟨head,loop⟩ := bytes.split
    obtain ⟨clear,count⟩ := Slice.split (xs := [0x31,0xc0])
      (ys := [0xb9] ++ Native.word (n+1)) head
    refine (r.zeroA clear).bind ?_
    rintro b w ⟨atPC,rfl,z,di⟩
    refine (atPC.copyCount count small).bind ?_
    rintro c u ⟨here,rfl,regs⟩
    refine (Bulk.fill (Bulk.iteration (p := p+7) (k := 0) loop (.inl ⟨rfl,rfl⟩))
      r.1.cells here.2 (by simp [regs,Table.get_set,di,dst]) (by simp [regs,Table.get_set,z])
      (by simp [regs,Table.get_set]) small room).mono ?_
    rintro d v ⟨rip,_,keep,df,cells,outside⟩
    exact here.afterFill rip keep df cells outside

theorem InFrame.writeOutputs (r : InFrame F st ws p y)
    (bytes : Slice im p ([0x4c,0x89,0xef,0x48,0x8d,0xb4,0x24] ++ Native.word (8*i) ++
      [0xb9] ++ Native.word vs.length ++ copyWords))
    (vals : ExactWords ws i vs)
    (pos : 0 < vs.length) (limit : vs.length ≤ s.count) (fit : i+vs.length ≤ size/8) :
    Reaches X (fun b w => InFrame F st ws (p+34) ⟨b,w,y.f⟩ ∧ ExactVector X w s vs)
      (6*vs.length+1+2) y.a y.v := by
  have := F.small
  have small : vs.length < 2^32 := by omega
  obtain ⟨arr,dest⟩ := r.1.backing.arguments
  have source := r.1.cells.vector pos fit
  have apart := F.results_apart r.1.cells pos fit limit
  obtain ⟨head,loop⟩ := bytes.split
  rw [List.append_assoc _ [0xb9]] at head
  obtain ⟨setup,count⟩ := head.split
  refine (r.startOutputs setup (by omega)).bind ?_
  rintro b w ⟨here,rfl,di,si⟩
  refine (here.copyCount count small).bind ?_
  rintro c u ⟨atPC,rfl,regs⟩
  refine (Bulk.copy loop (dest (by omega)) source apart atPC.2
    (by simp [regs,Table.get_set,si]) (by simp [regs,Table.get_set,di])
    (by simp [regs,Table.get_set]) pos small (Nat.le_refl _) limit).mono ?_
  rintro d v ⟨rip,_,keep,df,cells,outside⟩
  exact ⟨atPC.afterOutputs rip keep df outside,vals.copied limit cells⟩

#print axioms InFrame.readInputs
#print axioms InFrame.zeroLocals
#print axioms InFrame.writeOutputs

end LeanExe.X86.Execution
