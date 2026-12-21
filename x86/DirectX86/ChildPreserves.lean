module

public import DirectX86.ChildSite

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

theorem Kept.parent {val : U64}
    (keep : Kept m X (F.child first count next) h v w)
    (inside : Region.inside ⟨p,8⟩ s.stack ∨ Region.inside ⟨p,8⟩ s.args)
    (lower : Region.apart ⟨p,8⟩ (F.child first count next).stack)
    (vector : Region.apart ⟨p,8⟩ (F.child first count next).args)
    (old : word X v p val) : word X w p val := by
  intro k access
  apply keep (old k access)
  · rcases inside with st | arg
    · exact st.private (F.clean _ (.tail _ List.mem_cons_self))
    · exact arg.private (F.clean _ (.tail _ (.tail _ List.mem_cons_self)))
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lower
    rcases List.mem_cons.mp mem with rfl | rest
    · exact vector
    rcases inside with st | arg
    · exact st.separate (F.placed.stack (.tail _ rest))
    · exact arg.separate (F.placed.args rest)

theorem Window.parent_args (win : Window size first count)
    (keep : Kept m X (F.child first count next) h v w) (old : Backing F v)
    (bound : i < s.count) : ∃ val, word X w (s.vector.toNat + 8*i) val := by
  have point : Region.inside ⟨s.vector.toNat + 8*i,8⟩ s.args := by
    simp only [Region.inside,Site.args]
    omega
  obtain ⟨val,read⟩ := old.vector i bound
  have nest := win.nested F next
  have sep := (F.placed.stack (r := s.args) (by simp)).symm
  exact ⟨val,Kept.parent keep (.inr point)
    (point.separate (nest.stack.separate sep.symm).symm)
    (point.separate (nest.vector.separate sep.symm).symm) read⟩

theorem Window.parent_saves (win : Window size first count)
    (keep : Kept m X (F.child first count next) h v w) (old : Backing F v)
    (bound : i < 3) : word X w (F.layout.sp.toNat + 8*i) (saved x.a F.caller i).toBitVec := by
  have point : Region.inside ⟨F.layout.sp.toNat + 8*i,8⟩ F.layout.saves := by
    simp only [Region.inside,StackMap.saves]
    omega
  have sep := win.saves F next
  refine Kept.parent keep (.inl ?_) (point.separate sep.1) (point.separate sep.2) (old.saves i bound)
  have outer := F.layout.saves_inside
  exact ⟨Nat.le_trans outer.1 point.1,Nat.le_trans point.2 outer.2⟩

theorem Window.parent_frame (win : Window size first count)
    (back : Returned m im X (F.child first count next) h y t status vs z)
    (old : Backing F y.v) (bound : s.stackLow + 8*(i+1) ≤ s.stackTop) :
    ∃ val, word X z.v (s.stackLow + 8*i) val := by
  by_cases below : s.stackLow + 8*(i+1) ≤ F.layout.bp.toNat
  · exact back.frame _ below
  have := F.layout.aligned
  have := F.placed.floor
  by_cases arg : F.layout.bp.toNat + 8*first ≤ s.stackLow + 8*i ∧
      s.stackLow + 8*i < F.layout.bp.toNat + 8*first + 8*count
  · let j := (s.stackLow + 8*i - (F.layout.bp.toNat + 8*first)) / 8
    have written := back.writable j (by dsimp [Allocation.child,j]; omega)
    simp only [Allocation.child,win.address F] at written
    rwa [show F.layout.bp.toNat + 8*first + 8*j = s.stackLow + 8*i by dsimp [j]; omega] at written
  obtain ⟨val,held⟩ := old.stack i bound
  refine ⟨val, Kept.parent back.caller (.inl ?_) ?_ ?_ held⟩
  · simp only [Region.inside,Site.stack]
    omega
  · simp only [Region.apart,Site.stack,Allocation.child]
    omega
  · simp only [Region.apart,Site.args,Allocation.child,win.address F]
    omega

theorem Window.recover (win : Window size first count)
    (back : Returned m im X (F.child first count next) h y t status vs z)
    (old : Backing F y.v) : Backing F z.v :=
  ⟨back.apart,back.installed,Kept.trans old.caller ((win.nested F next).kept back.caller),
    fun _ => win.parent_frame back old,fun _ => win.parent_args back.caller old,
    fun _ => win.parent_saves back.caller old⟩

#print axioms Window.recover

end LeanExe.X86.Execution
