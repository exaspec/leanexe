module

public import DirectX86.CopySetup
public import DirectX86.WriteResult
public import DirectX86.CallerCells
public import DirectX86.DirectLocals

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

variable {arr : Words} {ptr : U64}

theorem Still.stack (keep : Still a b) : b.gpr.get .rsp = a.gpr.get .rsp :=
  keep _ (.inl rfl)

theorem Still.instanceReg (keep : Still a b) : b.gpr.get .r12 = a.gpr.get .r12 :=
  keep _ (.inr (.inl rfl))

theorem Still.vectorReg (keep : Still a b) : b.gpr.get .r13 = a.gpr.get .r13 :=
  keep _ (.inr (.inr (.inl rfl)))

theorem Still.retains (keep : Still a b) : Retains a b :=
  fun g h => keep g (.inr (.inr (.inr h)))

theorem Still.trans {c : IntRegs} (ab : Still a b) (bc : Still b c) : Still a c :=
  fun g h => (bc g h).trans (ab g h)

theorem InFrame.afterFill (r : InFrame F st ws p y) (rip : b.rip = pc s.code q)
    (keep : Still y.a b) (df : b.flags.df = y.a.flags.df)
    (data : Cells X s.code (text im) F.layout.bp (size/8) us w)
    (outside : Outside X F.layout.bp (size/8) y.v w) :
    InFrame F st us q ⟨b,w,y.f⟩ :=
  ⟨r.1.scratch outside data (keep.stack.trans r.1.rsp) keep.instanceReg keep.vectorReg
    keep.retains df r.1.fp,rip⟩

theorem AtWords.placed (h : AtWords arr 0 args) :
    AtWords (Copy.placed ws arr args.length) 0 args := by
  intro i x found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  simpa only [Copy.placed,Nat.zero_add,ite_eq_left lt] using h i x found

theorem ExactWords.copied (h : ExactWords ws i vs) (room : vs.length ≤ s.count)
    (data : Cells X s.code (text im) s.vector s.count
      (Copy.placed arr (fromSlot ws i) vs.length) w) :
    ExactVector X w s vs := by
  intro j x found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have slot := cell_word data (Nat.lt_of_lt_of_le lt room)
  simpa only [Copy.placed,ite_eq_left lt,fromSlot,h _ _ found] using slot

theorem InFrame.afterOutputs (r : InFrame F st ws p y) (rip : b.rip = pc s.code q)
    (keep : Still y.a b) (df : b.flags.df = y.a.flags.df)
    (outside : Outside X s.vector s.count y.v w) :
    InFrame F st ws q ⟨b,w,y.f⟩ := by
  have wrote : Writes X s.args.contains y.v w := Writes.of_outside outside fun _ l u => ⟨l,u⟩
  exact ⟨r.1.output wrote (keep.stack.trans r.1.rsp) (keep.instanceReg.trans r.1.instanceReg)
    (keep.vectorReg.trans r.1.vectorReg) keep.retains (df.trans r.1.df) r.1.fp,rip⟩

theorem Allocation.results_apart (F : Allocation m im X s h x size debit stop)
    (cells : Cells X s.code (text im) F.layout.bp (size/8) ws v)
    (pos : 0 < n) (room : i+n ≤ size/8) (space : n ≤ s.count) :
    (addr F.layout.bp i).toNat + 8*n ≤ s.vector.toNat ∨
    s.vector.toNat + 8*s.count ≤ (addr F.layout.bp i).toNat := by
  rw [cells.address (by omega)]
  have := F.apart (by omega)
  omega

#print axioms AtWords.placed
#print axioms ExactWords.copied
#print axioms InFrame.afterOutputs
#print axioms Allocation.results_apart

end LeanExe.X86.Execution
