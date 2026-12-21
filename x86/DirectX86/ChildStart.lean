module

public import DirectX86.LinkStore

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

variable {first count next : Nat} {r d : Region} {z : Machine}
  {status : UInt32}

variable {exit target : Nat} {ty : Wasm.FuncType}

structure Entered (F : Allocation m im X s h x size debit stop) (st : Wasm.Store α)
    (ws : Words) (first count next idx : Nat) (args : List Wasm.Value) (y : Machine) : Prop where
  suspended : Paused F first count ws y
  ready : Ready m im idx X (F.child first count next) args st y.a y.v
  start : Start m im X (F.child first count next) h idx st args y

theorem InFrame.enter (r : InFrame F st ws p y)
    (ops : Interval.CallBytes im p first target exit) (win : Window size first count)
    (entry : im.entries[idx]? = some target) (sig : signature m idx = some ty)
    (types : typed args ty.params) (fits : max ty.params.length ty.results.length ≤ count)
    (inputs : AtWords ws first args) :
    Reaches X (fun b w => Entered F st ws first count (p+16) idx args ⟨b,w,y.f⟩) 3 y.a y.v := by
  have := F.layout.top
  have := F.layout.base
  have := F.placed.top
  have := F.link_pos
  have := F.layout.aligned
  have room := ops.endPos
  have cells := r.1.cells
  obtain ⟨_,returnWord⟩ := r.1.backing.link
  refine (ops.launch r.2 cells.low cells.text (r.1.rsp.trans F.link_sp) (by omega) (by omega)
    returnWord).mono ?_
  rintro b w ⟨rip,regs,df,rfl⟩
  obtain ⟨back,after,data,world,saved⟩ := r.1.after_push win (p+16)
  have params := win.vector after inputs (by rw [typed.length types]; omega)
  have place := win.placed F (show p+16 ≤ im.code.size by omega)
  have call : Ready m im idx X (F.child first count (p+16)) args st b
      (F.pushed y.v (p+16)) := by
    refine ⟨⟨place,back.apart,F.policy,F.cpu,back.code,?_,df.trans r.1.df,
      ?_,?_,saved,?_,⟨ty,sig,types,fits⟩,params,?_,data⟩,target,entry,rip⟩
    · have := F.room
      simp only [regs,Table.get_set_self,Allocation.child]
      omega
    · simp [regs,Table.get_set,r.1.instanceReg,Allocation.child]
    · simp [regs,Table.get_set,r.1.rsp,Allocation.child]
    · intro i bound
      change s.stackLow + 8*(i+1) ≤ F.layout.bp.toNat at bound
      exact back.stack i (by omega)
    · intro j lt
      exact ⟨_,win.words after j lt⟩
  refine ⟨⟨win,back,after,?_,?_,r.1.retained.trans ?_⟩,call,call.toPrepared,r.1.fp,
    world,r.1.admits,(win.nested F _).clean F.clean⟩
  · simp [regs,Table.get_set,r.1.instanceReg]
  · simp [regs,Table.get_set,r.1.vectorReg]
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [regs,Table.get_set]

#print axioms InFrame.enter

end LeanExe.X86.Execution
