module

public import DirectX86.Subsite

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

def Allocation.child (F : Allocation m im X s h x size debit stop) (first count next : Nat) :
    Site :=
  { s with
    vector := addr F.layout.bp first, count := count, budget := F.balance,
    stackTop := F.layout.bp.toNat, returnTo := pc s.code next }

theorem Allocation.nested_space (F : Allocation m im X s h x size debit stop)
    (first count next : Nat) :
    s.stackBytes ≤ (F.child first count next).stackBytes + debit := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.accounts
  have := F.layout.base
  have := F.layout.top
  simp only [Site.stackBytes,child]
  omega

structure Window (size first count : Nat) : Prop where
  index : first < size/8
  fits : first + count ≤ size/8

theorem Window.address (win : Window size first count)
    (F : Allocation m im X s h x size debit stop) :
    (addr F.layout.bp first).toNat = F.layout.bp.toNat + 8*first := by
  have base : BitVec.toNat F.layout.bp + size = F.layout.sp.toNat := F.layout.base
  have := F.layout.top
  have := F.placed.top
  have := win.index
  simp [addr,disp,Bits.ofNat,Bits.toNat,BitVec.toNat_add]
  omega

theorem Window.nested (win : Window size first count)
    (F : Allocation m im X s h x size debit stop) (next : Nat) :
    Subsite (F.child first count next) s := by
  have := F.layout.top
  have := F.layout.base
  have := F.layout.bottom
  have := win.fits
  refine ⟨rfl,rfl,rfl,by dsimp [Allocation.child]; omega,?_⟩
  simp only [Site.args,Allocation.child,Site.stack,Region.inside,win.address F]
  omega

theorem Window.placed (win : Window size first count)
    (F : Allocation m im X s h x size debit stop) (ret : next ≤ im.code.size) :
    Placed (F.child first count next) m im := by
  refine (win.nested F next).placed F.placed F.aligned ?_ F.room ?_ ?_
  · have := F.layout.aligned
    simp only [Allocation.child,win.address F]
    omega
  · have low : s.code + im.code.size < 2^47 := F.placed.low _ List.mem_cons_self
    exact Nat.lt_of_le_of_lt (Nat.mod_le (s.code+next) (2^64)) (by omega)
  · have := F.layout.bottom
    simp only [Region.apart,Site.stack,Site.args,Allocation.child,win.address F]
    omega

theorem StackMap.saves_inside (l : StackMap s size) : l.saves.inside s.stack := by
  have := l.top
  have := l.base
  have := l.bottom
  simp only [saves,Site.stack,Region.inside]
  omega

theorem StackMap.scratch_inside (l : StackMap s size) : l.scratch.inside s.stack := by
  have := l.top
  have := l.base
  have := l.bottom
  simp only [scratch,Site.stack,Region.inside]
  omega

theorem StackMap.word_inside (l : StackMap s size) (bound : i < size/8) :
    Region.inside ⟨l.bp.toNat+8*i,8⟩ s.stack := by
  have := l.top
  have := l.base
  have := l.bottom
  simp only [Site.stack,Region.inside]
  omega

theorem Window.saves (win : Window size first count)
    (F : Allocation m im X s h x size debit stop) (next : Nat) :
    F.layout.saves.apart (F.child first count next).stack ∧
    F.layout.saves.apart (F.child first count next).args := by
  have := F.layout.base
  have := F.layout.bottom
  have := win.fits
  simp only [Region.apart,StackMap.saves,Site.stack,Site.args,Allocation.child,win.address F]
  omega

#print axioms Window.placed
#print axioms Window.saves

end LeanExe.X86.Execution
