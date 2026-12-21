module

public import DirectX86.FrameRange
public import DirectX86.Remainder

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {f : Frame} {start stop ret : Nat} {fn : Function}

structure Departures (v : View) (ret stop : Nat) : Prop where
  normal : LabelAt v v.frame.returned ret
  exit : LabelAt v v.frame.exit (stop-21)
  finish : ∃ a b c d : Builder, a.code.size = ret ∧ Seen v (resultCopy v.frame) a () b ∧
    Seen v (raw [0x31,0xc0]) b () c ∧ Seen v (jump v.frame.exit) c () d
  bounds : ∃ a b : Builder, LabelAt v v.frame.bounds a.code.size ∧ Seen v (fault v.frame 2) a () b
  divide : ∃ a b : Builder, LabelAt v v.frame.division a.code.size ∧ Seen v (fault v.frame 3) a () b

theorem Seen.departures (h : Seen v (outbound v.frame) a () b)
    (endPos : b.code.size+21 = stop) : Departures v a.code.size stop := by
  unfold outbound at h
  obtain ⟨_,_,ret,tail⟩ := h.split (mark_t _) (by
    with_reducible (repeat' first | apply copy_t | apply fault_t | span_step | intro))
  obtain ⟨_,_,result,tail⟩ := tail.split (copy_t _) (by preserve)
  obtain ⟨_,_,zero,tail⟩ := tail.split (raw_t _) (by preserve)
  obtain ⟨_,_,skip,tail⟩ := tail.split (jump_t _) (by preserve)
  obtain ⟨_,_,mem,tail⟩ := tail.split (mark_t _) (by preserve)
  obtain ⟨_,_,faultMem,tail⟩ := tail.split (fault_t _ _) (by preserve)
  obtain ⟨_,_,div,tail⟩ := tail.split (mark_t _) (by preserve)
  obtain ⟨_,_,faultDiv,finish⟩ := tail.split (fault_t _ _) (fun _ => mark_t _)
  refine ⟨ret.mark.1,?_,⟨_,_,_,_,ret.mark.2,result,zero,skip⟩,
    ⟨_,_,?_,faultMem⟩,⟨_,_,?_,faultDiv⟩⟩
  · rw [← endPos,Nat.add_sub_cancel,finish.mark.2]
    exact finish.mark.1
  · rw [mem.mark.2]; exact mem.mark.1
  · rw [div.mark.2]; exact div.mark.1

theorem Edges.departures (h : Edges v fn start stop a b) : Departures v b.code.size stop := by
  obtain ⟨_,out,pos⟩ := h.finish
  exact out.departures pos

#print axioms Edges.departures

end LeanExe.X86.Native.Interval
