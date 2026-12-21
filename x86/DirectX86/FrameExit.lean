module

public import DirectX86.FrameClosing
public import DirectX86.StatusPath
public import DirectX86.ResultWords
public import DirectX86.Land

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

open Interval

variable {status : UInt32} {ts : List Wasm.ValueType}

theorem InFrame.leave (r : InFrame F st ws p y)
    (set : StatusPath im p (stop-21) status)
    (vals : ExactVector X y.v s vs) (ok : typed vs ts) (fit : vs.length ≤ s.count) :
    Reaches X (fun b w => Returned m im X s h x st status vs ⟨b,w,y.f⟩ ∧
      ExactVector X w s vs) 7 y.a y.v := by
  refine (set r.2 r.1.cells.low r.1.cells.text).bind (k := 5) ?_
  rintro b w ⟨rip,regs,df,rfl⟩
  have exit : InFrame F st ws (stop-21) ⟨b,y.v,y.f⟩ := by
    refine ⟨⟨r.1.backing,r.1.data,r.1.world,r.1.admits,r.1.cells,?_,?_,?_,
      ?_,df.trans r.1.df,r.1.fp⟩,rip⟩
    · simp [regs,Table.get_set,r.1.rsp]
    · simp [regs,Table.get_set,r.1.instanceReg]
    · simp [regs,Table.get_set,r.1.vectorReg]
    · refine r.1.retained.trans ?_
      rintro g (rfl | rfl | rfl | rfl) <;> simp [regs,Table.get_set]
  refine (exit.refunded (status := status) ?_ (vals.arguments F.placed ok fit) fit).mono ?_
  · simp [regs,Table.get_set]
  · rintro c u ⟨out,step⟩
    exact ⟨out,vals.refund F.placed fit step⟩

theorem InFrame.fail (r : InFrame F st ws p y) (set : StatusPath im p (stop-21) status) :
    Reaches X (fun b w => Returned m im X s h x st status [] ⟨b,w,y.f⟩) 7 y.a y.v := by
  have vals : ExactVector X y.v s [] := by intro i u hit; simp at hit
  exact (r.leave set vals (show typed [] [] from trivial) (Nat.zero_le _)).mono
    fun _ _ hit => hit.1

variable {view : View} {ret : Nat}

theorem InFrame.bounds (r : InFrame F st ws p y)
    (out : Departures view ret stop) (image : view.image = im)
    (atLabel : LabelAt view view.frame.bounds p) :
    Reaches X (fun b w => Returned m im X s h x st 2 [] ⟨b,w,y.f⟩) 7 y.a y.v := by
  obtain ⟨a,b,mark,trap⟩ := out.bounds
  subst im
  rw [atLabel.unique mark] at r
  exact r.fail (trap.trap (.inr (.inl rfl)) out.exit)

theorem InFrame.divide (r : InFrame F st ws p y)
    (out : Departures view ret stop) (image : view.image = im)
    (atLabel : LabelAt view view.frame.division p) :
    Reaches X (fun b w => Returned m im X s h x st 3 [] ⟨b,w,y.f⟩) 7 y.a y.v := by
  obtain ⟨a,b,mark,trap⟩ := out.divide
  subst im
  rw [atLabel.unique mark] at r
  exact r.fail (trap.trap (.inr (.inr rfl)) out.exit)

#print axioms InFrame.leave
#print axioms InFrame.bounds
#print axioms InFrame.divide

end LeanExe.X86.Execution
