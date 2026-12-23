module

public import DirectX86.GuardCalc
public import DirectX86.FrameSlot
public import DirectX86.InvokeRange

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

open _root_.X86.Insn _root_.X86.Encode _root_.X86.Decode Loop

theorem setcc_bytes (pred : Cond) :
    [0x0f,0x90+(condCode pred).toUInt8,0xc0].map UInt8.toBitVec ∈
      Bytes.portable (flagCode pred) := by
  cases pred <;> decide +kernel

theorem InFrame.materialize (r : InFrame F st ws p y) (pred : Cond)
    (slice : Slice im p (Native.setcc (condCode pred).toUInt8)) :
    Reaches X (fun a v => InFrame F st ws (p+6) ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = Bits.ofBool 64 (pred.holds y.a.flags)) 2 y.a y.v := by
  obtain ⟨first,second⟩ := Slice.split (xs := [0x0f,0x90+(condCode pred).toUInt8,0xc0])
    (ys := [0x0f,0xb6,0xc0]) slice
  have enc := first.matches (setcc_bytes pred)
  have wid := second.matches (op := widen) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => setCode ?_
  refine Slot.step cells.text cells.low wid rfl fun _ _ _ _ _ => Loop.extend ?_
  rw [Reaches]
  refine ⟨r.next (.of_keeps ?_) rfl rfl,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp only [IntRegs.set,Table.get_set_self,Loop.extract]

#print axioms InFrame.materialize

end LeanExe.X86.Execution
