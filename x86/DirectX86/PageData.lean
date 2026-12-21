module

public import DirectX86.PageTest
public import DirectX86.DataWrite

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

open Wasm

def withPages (st : Store α) (count : Nat) := {st with mem := {st.mem with pages := count}}

theorem Resident.pages_pos (r : Resident F st ws y) :
    (y.a.gpr.get .r12 + 8).toNat = s.pages.base := by
  rw [r.instanceReg]
  have := F.placed.instance_low
  exact Nat.mod_eq_of_lt (by omega : s.instancePtr.base.toNat + 8 < 2^64)

theorem Site.inPages (hit : s.pages.contains i) : s.context.contains i := by
  simp only [Site.pages,Site.context,Region.contains] at hit ⊢
  omega

theorem Data.grow {balance : U64} (data : Data m X s.instancePtr st v balance)
    (place : Placed s m im) (shape : Shape m (withPages st n))
    (writes : Writes X s.pages.contains v w)
    (held : word X w s.pages.base (Bits.ofNat 64 n)) :
    Data m X s.instancePtr (withPages st n) w balance := by
  refine data.update writes (fun _ hit _ => hit) shape held
    (data.keepGlobals writes ?_) (data.keepHeap writes ?_)
  · exact fun _ hit changed => (place.context (by simp)).exclude (Site.inPages changed) hit
  · exact fun _ hit changed => (place.context (by simp)).exclude (Site.inPages changed) hit

theorem InFrame.savePages (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw recordPages) first () last) (image : view.image = im)
    (shape : Shape m (withPages st n)) (rax : y.a.gpr.get .rax = Bits.ofNat 64 n) :
    Reaches X (fun a v => InFrame F (withPages st n) ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = y.a.gpr.get .rcx) 2 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  obtain ⟨store,mov⟩ := Slice.split (xs := [0x49,0x89,0x44,0x24,8]) (ys := [0x48,0x89,0xc8]) bytes
  have put := store.matches (op := Bounds.storeAt .r12 .rax 8) (by decide +kernel)
  have give := mov.matches (op := _root_.X86.Demo.mov .rax .rcx) (by decide +kernel)
  have cell := r.1.header (d := 8) (by decide) (by decide) r.1.data.pages
  refine (r.storeWordAt (t := withPages st n) put rfl cell ?_ rfl ?_).bind (k := 1) ?_
  · rw [r.1.pages_pos]
    intro j lo hi
    exact ⟨s.context,by simp [Site.context,Instance.regions],Site.inPages ⟨lo,hi⟩⟩
  · rw [r.1.pages_pos,rax]
    intro w writes held
    exact r.1.data.grow F.placed shape writes held
  rintro b w ⟨atPC,regs⟩
  have cells := atPC.1.cells
  refine Slot.step cells.text cells.low give atPC.2 fun _ _ _ _ _ =>
    SetsKeepingDF.mov _ _ _ _ fun f df => ?_
  rw [Reaches,pos]
  refine ⟨atPC.next (.of_keeps ?_) df rfl,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp [IntRegs.set,Table.get_set_self,regs]

#print axioms InFrame.savePages

end LeanExe.X86.Execution
