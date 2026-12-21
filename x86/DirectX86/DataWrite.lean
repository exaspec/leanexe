module

public import DirectX86.FrameData
public import DirectX86.HeapBytes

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

variable {balance : U64}

def Site.pages (s : Site) : Region := ⟨s.instancePtr.base.toNat+8,8⟩

def GlobalsAt (X : Setting) (v : MachineView) (s : Site) (st : Wasm.Store α) :=
  ∀ i x, st.globals.globals[i]? = some x →
    ∃ w, Represents w x ∧ word X v (s.instancePtr.globals.toNat+8*i) w

theorem Data.keepGlobals (data : Data m X s.instancePtr st v balance)
    (writes : Writes X P v w) (away : clear P (s.globals m)) : GlobalsAt X w s st := by
  intro i val hit
  obtain ⟨old,rep,cell⟩ := data.global _ _ hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [data.toShape.length] at lt
  refine ⟨old,rep,writes.word cell ?_⟩
  intro j has
  apply away
  simp only [Site.globals,Region.contains] at has ⊢
  omega

theorem Data.keepHeap (data : Data m X s.instancePtr st v balance)
    (writes : Writes X P v w) (away : clear P (s.heap m)) :
    Heap X w s.instancePtr.heap.toNat (65536*capacity m) st.mem := by
  intro i lt k access
  apply writes.keep (data.bytes i lt k access)
  intro j has
  apply away
  simp only [Site.heap,Region.contains,List.length_cons,List.length_nil] at has ⊢
  omega

theorem Data.update (data : Data m X s.instancePtr st v balance)
    (writes : Writes X P v w)
    (allowed : ∀ i, P i → s.context.contains i → s.pages.contains i)
    (shape : Shape m t)
    (pages : word X w s.pages.base (Bits.ofNat 64 t.mem.pages))
    (globals : GlobalsAt X w s t)
    (bytes : Heap X w s.instancePtr.heap.toNat (65536*capacity m) t.mem) :
    Data m X s.instancePtr t w balance := by
  refine ⟨shape,writes.word data.base ?_,pages,writes.word data.cap ?_,writes.word data.table ?_,
    writes.word data.funds ?_,writes.word data.callback ?_,globals,bytes⟩
  all_goals
    intro i hit bad
    simp only [Region.contains] at hit
    have := allowed i bad (by simp only [Region.contains,Site.context]; omega)
    simp only [Site.pages,Region.contains] at this
    omega

theorem Data.change (data : Data m X s.instancePtr st v balance)
    (writes : Writes X P v w) (away : clear P s.context)
    (shape : Shape m t) (same : t.mem.pages = st.mem.pages)
    (globals : GlobalsAt X w s t)
    (bytes : Heap X w s.instancePtr.heap.toNat (65536*capacity m) t.mem) :
    Data m X s.instancePtr t w balance := by
  refine data.update writes (fun i bad hit => (away i hit bad).elim) shape ?_ globals bytes
  rw [same]
  refine writes.word data.pages ?_
  intro i hit
  apply away
  simp only [Site.context,Site.pages,Region.contains] at hit ⊢
  omega

#print axioms Data.update
#print axioms Data.change

end LeanExe.X86.Execution
