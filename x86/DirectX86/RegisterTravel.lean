module

public import DirectX86.FrameTravel
public import DirectX86.RegisterInterval
public import DirectX86.RegisterSlice

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {k : Nat} {tree : Runtime.Tree k}

theorem context_of_slice {xs : List UInt8} (slice : Slice im p xs) :
    ∃ pre post : List Byte, pre.length = p ∧ text im = pre ++ (xs.map UInt8.toBitVec ++ post) := by
  have eq : ((text im).drop p).take xs.length = xs.map UInt8.toBitVec := by
    rw [text, ← List.map_drop, ← List.map_take, slice.eq]
  refine ⟨(text im).take p, ((text im).drop p).drop xs.length, ?_, ?_⟩
  · rw [List.length_take, text_size, Nat.min_eq_left (by have := slice.bound; omega)]
  · rw [← eq,List.take_append_drop,List.take_append_drop]

theorem InFrame.register (r : InFrame F st ws p y)
    (slice : Slice im p (Register.body tree)) (small : k ≤ 3) (room : k < size/8)
    (charge : debit = size + 24 + 8*peak tree) :
    let tuple := Register.args k ws
    let value := (tree.close tuple).eval.toUInt64
    Reaches X (fun a v => InFrame F st (put ws k value)
      (p+(Register.body tree).length) ⟨a,v,y.f⟩) (1+Register.steps tuple tree+k) y.a y.v := by
  intro tuple value
  let low := Bits.ofNat 64 (F.layout.bp.toNat-8*peak tree)
  have below := F.placed.room
  have space := F.space
  unfold Site.stackBytes at space
  have top := F.layout.top
  have base := F.layout.base
  have funds := F.enough
  have adj : low.toNat + 8*peak tree = F.layout.bp.toNat := by
    have small : F.layout.bp.toNat < 2^64 := F.layout.bp.isLt
    change (F.layout.bp.toNat-8*peak tree) % 2^64 + _ = _
    omega
  have bottom : s.stackLow ≤ low.toNat := by omega
  obtain ⟨tmp,cells⟩ := F.placed.stack_cells r.1.backing.apart r.1.backing.stack
    r.1.cells.text low (peak tree) bottom (by omega) (by have := F.layout.aligned; omega)
    (by rw [text_size]; have := F.placed.before_stack; omega)
  obtain ⟨pre,post,pos,img⟩ := context_of_slice slice
  have atOp := r.slots
  rw [img, ← pos] at atOp
  rw [img] at cells
  have run := Register.evaluate tree small room ws pre post atOp cells adj
  rw [← img, pos] at run
  refine run.mono ?_
  rintro b w ⟨⟨rip,sp,stored⟩,inst,vec,keep,step,df⟩
  exact ⟨r.1.local step bottom (by omega) stored sp inst vec keep df r.1.fp,rip⟩

#print axioms context_of_slice
#print axioms InFrame.register

end LeanExe.X86.Execution
