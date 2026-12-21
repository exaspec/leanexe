module

public import DirectX86.ArgumentArea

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

def Allocation.pushed (F : Allocation m im X s h x size debit stop) (v : MachineView) (next : Nat) :=
  putBytes v F.link.toNat (pc s.code next).toBytes

theorem Allocation.push (F : Allocation m im X s h x size debit stop)
    (apart : v.kernel.space.Apart) (first count next : Nat) :
    Writes X (F.child first count next).stack.contains v (F.pushed v next) := by
  have := F.room
  have := F.link_pos
  refine Writes.put apart ?_
  intro i lo hi
  change i < F.link.toNat + 8 at hi
  simp only [Allocation.child,Site.stack,Region.contains]
  omega

theorem Resident.after_push (r : Resident F st ws y) (win : Window size first count) (next : Nat) :
    let w := F.pushed y.v next
    Backing F w ∧ Cells X s.code (Interval.text im) F.layout.bp (size/8) ws w ∧
    Data m X s.instancePtr st w F.balance ∧ h.world st.host w ∧
    word X w (F.layout.bp.toNat-8) (pc s.code next) := by
  have write := F.push r.backing.apart first count next
  have sub := (win.nested F next).stack
  have owned : ∀ i, (F.child first count next).stack.contains i → s.owned m i :=
    fun _ e => Site.owns_local (.inl (sub.mem e))
  refine ⟨r.backing.change write owned (fun _ e => (win.saves F next).1.exclude e),
    write.cells r.cells ?_ ?_,r.data.stable F.placed write (fun _ e => .inl (sub.mem e)),
    (write.weaken owned).preserves F.stable F.clean r.world,?_⟩
  · rw [Interval.text_size]
    exact fun i hit mem => F.placed.text i hit (owned _ mem)
  · have := F.layout.bottom
    intro i hit inside
    simp only [Region.contains,Site.stack,Allocation.child] at hit inside
    omega
  · rw [← F.link_pos]
    obtain ⟨_,link⟩ := r.backing.link
    exact mapped.put link r.backing.apart rfl

#print axioms Resident.after_push

end LeanExe.X86.Execution
