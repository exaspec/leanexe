module

public import DirectX86.ChildSite
public import DirectX86.SubsiteReturn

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

theorem Window.parent_args (win : Window size first count)
    (keep : Kept m X (F.child first count next) h v w) (old : Backing F v)
    (bound : i < s.count) : ∃ val, word X w (s.vector.toNat + 8*i) val := by
  obtain ⟨val, read⟩ := old.vector i bound
  exact ⟨val, (win.nested F next).argument F.placed F.clean keep bound read⟩

theorem Window.parent_saves (win : Window size first count)
    (keep : Kept m X (F.child first count next) h v w) (old : Backing F v)
    (bound : i < 3) : word X w (F.layout.sp.toNat + 8*i) (saved x.a F.caller i).toBitVec := by
  have point : Region.inside ⟨F.layout.sp.toNat + 8*i,8⟩ F.layout.saves := by
    simp only [Region.inside,StackMap.saves]
    omega
  have sep := win.saves F next
  refine (win.nested F next).parent F.placed F.clean keep (.inl ?_)
    (point.separate sep.1) (point.separate sep.2) (old.saves i bound)
  have outer := F.layout.saves_inside
  exact ⟨Nat.le_trans outer.1 point.1,Nat.le_trans point.2 outer.2⟩

theorem Window.parent_frame (win : Window size first count)
    (back : Returned m im X (F.child first count next) h y t status vs z)
    (old : Backing F y.v) (bound : s.stackLow + 8*(i+1) ≤ s.stackTop) :
    ∃ val, word X z.v (s.stackLow + 8*i) val := by
  have := F.layout.aligned
  refine (win.nested F next).frame F.placed F.clean ?_ ?_ old.stack back.caller back bound
  · exact this
  · simp only [Allocation.child, win.address F]
    omega

theorem Window.recover (win : Window size first count)
    (back : Returned m im X (F.child first count next) h y t status vs z)
    (old : Backing F y.v) : Backing F z.v :=
  ⟨back.apart,back.installed,Kept.trans old.caller ((win.nested F next).kept back.caller),
    fun _ => win.parent_frame back old,fun _ => win.parent_args back.caller old,
    fun _ => win.parent_saves back.caller old⟩

#print axioms Window.recover

end LeanExe.X86.Execution
