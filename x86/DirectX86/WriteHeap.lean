module

public import DirectX86.AccessGuard
public import DirectX86.HeapStore
public import DirectX86.HeapWide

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

variable {addr d : UInt32} {width : UInt8}

open _root_.X86.Insn

open Sim

def Written (X : Setting) (m : Wasm.Module) (s : Site) (before after : Wasm.Mem)
    (address : UInt32) (n : UInt8) (value : UInt64) :=
  ∀ v, Heap X v s.instancePtr.heap.toNat (65536*capacity m) before →
    v.kernel.space.Apart →
    Heap X (putBytes v (s.instancePtr.heap.toNat+address.toNat)
      (Bits.toBytes (value.toBitVec.setWidth (8*n.toNat))))
      s.instancePtr.heap.toNat (65536*capacity m) after

theorem InFrame.storeHeap {mem : Wasm.Mem} (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw (writeBytes width)) first () last)
    (image : view.image = im) (ok : ScalarWidth width)
    (hit : (y.a.gpr.get .rax).toNat = s.instancePtr.heap.toNat + addr.toNat)
    (limit : addr.toNat + width.toNat ≤ 65536 * capacity m)
    (input : y.a.gpr.get .rcx = value.toBitVec)
    (pages : mem.pages = st.mem.pages) (shape : Shape m {st with mem})
    (effect : Written X m s st.mem mem addr width value) :
    Reaches X (fun a v => InFrame F {st with mem} ws last.code.size ⟨a,v,y.f⟩)
      1 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  have op := bytes.matches (Memory.writeEncoding ok)
  have low := F.placed.heapRange
  have cells := r.1.cells
  have data := r.1.data
  have heap : Heap X y.v s.instancePtr.heap.toNat (65536*capacity m) st.mem := data.bytes
  have old := heap.read limit
  rw [← hit] at old
  refine Slot.step cells.text cells.low op r.2 fun _ _ _ plain restart =>
    Memory.storeAt (p := y.a.gpr.get .rax) ok plain restart rfl (by omega)
      cells.apart (old _ (.inr rfl)) (by simp [Execution.raw,Wasm.Mem.readBytes]) ?_
  let bs := Bits.toBytes (value.toBitVec.setWidth (8*width.toNat))
  have len : bs.length = width.toNat := by unfold bs; rw [Encode.length_toBytes]; omega
  have writes : Writes X (s.heap m).contains y.v
      (putBytes y.v (s.instancePtr.heap.toNat+addr.toNat) bs) := by
    refine Writes.put cells.apart ?_
    intro j lo hi
    simp only [Site.heap,Region.contains]
    omega
  have next : Data m X s.instancePtr {st with mem}
      (putBytes y.v (s.instancePtr.heap.toNat+addr.toNat) bs) F.balance := by
    refine data.change writes ?_ shape pages (data.keepGlobals writes ?_)
      (effect y.v heap cells.apart)
    · exact fun _ inside => (F.placed.context (r := s.heap m) (by simp)).exclude inside
    · exact fun _ inside => F.placed.heap.exclude inside
  rw [Reaches,pos]
  dsimp only
  rw [hit,input]
  exact r.change writes (fun j hj => ⟨s.heap m,by simp [Site.heap,Instance.regions],hj⟩) next rfl

theorem InFrame.writeHeap {mem : Wasm.Mem} (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Interval.transfer i width true) first () last)
    (image : view.image = im) (room : view.slots ≤ size/8) (ok : ScalarWidth width)
    (hit : (y.a.gpr.get .rax).toNat = s.instancePtr.heap.toNat + addr.toNat)
    (limit : addr.toNat + width.toNat ≤ 65536 * capacity m)
    (input : ws (i+1) = value)
    (pages : mem.pages = st.mem.pages) (shape : Shape m {st with mem})
    (effect : Written X m s st.mem mem addr width value) :
    Quiet X y (InFrame F {st with mem} ws last.code.size) := by
  obtain ⟨_,load,store⟩ := seen.write
  apply Quiet.after (r.getC load image room)
  rintro _ _ ⟨ready,rcx,rax⟩
  rw [input] at rcx
  apply Quiet.reaches (ready.storeHeap store image ok (by rw [rax,hit]) limit rcx pages shape effect)
  exact fun _ _ done => done

#print axioms InFrame.writeHeap

end LeanExe.X86.Execution
