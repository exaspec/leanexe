module

public import DirectX86.PageTest
public import DirectX86.Offset
public import DirectX86.AccessRange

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

def ScalarWidth (n : UInt8) := n = 1 ∨ n = 4 ∨ n = 8

theorem ScalarWidth.pos (ok : ScalarWidth width) : 0 < width.toNat := by
  rcases ok with rfl|rfl|rfl <;> decide

theorem ScalarWidth.lea (ok : ScalarWidth width) :
    ([0x48,0x8d,0x48,width].map UInt8.toBitVec) ∈
      Bytes.portable (Bounds.endAt (BitVec.ofNat 64 width.toNat)) := by
  rcases ok with rfl|rfl|rfl <;> decide +kernel

theorem InFrame.endAddress (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw (endBytes d width)) first () last) (image : view.image = im)
    (ok : ScalarWidth width) (rax : y.a.gpr.get .rax = addr.toUInt64.toBitVec) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = Bounds.sum addr d ∧ a.gpr.get .rcx = Bounds.endAddr addr d width)
      4 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  obtain ⟨low,rest⟩ := Slice.split (xs := [0x89,0xc0])
    (ys := ([0xb9] ++ Native.word d.toNat) ++ [0x48,0x01,0xc8,0x48,0x8d,0x48,width]) bytes
  obtain ⟨immed,rest⟩ := Slice.split (xs := [0xb9] ++ Native.word d.toNat)
    (ys := [0x48,0x01,0xc8,0x48,0x8d,0x48,width]) rest
  obtain ⟨add,lea⟩ := Slice.split (xs := [0x48,0x01,0xc8]) (ys := [0x48,0x8d,0x48,width]) rest
  have clean := low.matches (op := truncateA) (by decide +kernel)
  have offset := immed.matches (Bytes.offsetWord d)
  have plus := add.matches (op := User.alu .add .b64 .rax .rcx) (by decide +kernel)
  have endAt := lea.matches ok.lea
  have cells := r.1.cells
  refine Slot.step cells.text cells.low clean r.2 fun _ _ _ _ _ => Slot.truncate ?_
  refine Slot.step cells.text cells.low offset rfl fun _ _ _ _ _ => setImm ?_
  refine Slot.step cells.text cells.low plus rfl fun _ _ _ _ _ =>
    GPR.add64 .rax .rcx _ _ _ _ fun f df => ?_
  refine Slot.step cells.text cells.low endAt rfl fun _ _ _ _ _ =>
    Bounds.endAt_sets _ _ _ _ _ fun g df' => ?_
  rw [Reaches,pos]
  refine ⟨r.next (.of_keeps ?_) (df'.trans df) rfl,?_,?_⟩
  · intro g ne nc
    simp [IntRegs.set,Table.get_set,ne,nc]
  all_goals simp [IntRegs.set,Table.get_set,rax,Bounds.widen,Bounds.sum,Bounds.endAddr]

#print axioms InFrame.endAddress

end LeanExe.X86.Execution
