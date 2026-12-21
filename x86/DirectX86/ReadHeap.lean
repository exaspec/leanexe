module

public import DirectX86.AccessGuard
public import DirectX86.HeapLoad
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

theorem InFrame.readHeap {data : Bits (8*width.toNat)}
    (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Interval.transfer i width false) first () last)
    (image : view.image = im) (room : view.slots ≤ size/8) (ok : ScalarWidth width)
    (hit : (y.a.gpr.get .rax).toNat = s.instancePtr.heap.toNat + addr.toNat)
    (limit : addr.toNat + width.toNat ≤ 65536 * capacity m)
    (held : mapped X y.v (s.instancePtr.heap.toNat + addr.toNat) data.toBytes)
    (result : data.setWidth 64 = value.toBitVec) :
    Quiet X y (InFrame F st (put ws i value) last.code.size) := by
  subst im
  obtain ⟨atSave,op,save⟩ := seen.read
  obtain ⟨bytes,pos⟩ := op.raw
  have cells := r.1.cells
  have read := bytes.matches (Memory.readEncoding ok)
  have load : Reaches X (fun a v => InFrame F st ws atSave.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = value.toBitVec) 1 y.a y.v := by
    have low := F.placed.heapRange
    rw [← hit] at held
    refine Slot.step cells.text cells.low read r.2 fun _ _ _ plain restart =>
      Memory.loadAt (p := y.a.gpr.get .rax) ok plain restart rfl (by omega) (held _ (.inl rfl)) ?_
    rw [Reaches,pos]
    refine ⟨r.next (Free.still (g := .rax) (by simp [Free,Protected])) rfl rfl,?_⟩
    simp [IntRegs.set,Table.get_set,result]
  apply Quiet.after load
  rintro _ _ ⟨ready,equal⟩
  exact Quiet.reaches (ready.save save rfl room equal) fun _ _ hit => hit

#print axioms InFrame.readHeap

end LeanExe.X86.Execution
