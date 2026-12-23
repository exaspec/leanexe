module

public import DirectX86.TestRun
public import DirectX86.ChildSite
public import DirectX86.SiteCheck

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

open Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

theorem Slice.split (h : Slice im p (xs ++ ys)) :
    Slice im p xs ∧ Slice im (p+xs.length) ys := by
  have := h.bound
  rw [List.length_append] at this
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro j lt
    rw [h.read _ (by rw [List.length_append]; omega),List.getElem?_append_left lt]
  · intro j lt
    rw [Nat.add_assoc,h.read _ (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

structure CallBytes (im : Image) (p first target exit : Nat) : Prop where
  mov : matchesOp (text im) p 3 (_root_.X86.Demo.mov .rdi .r12) = true
  vector : matchesOp (text im) (p+3) 8 (Link.loadVector first) = true
  call : ∀ base, matchesOp (text im) (p+11) 5
    (.branch (.call .b64 (pc base target - pc base (p+16)))) = true
  test : matchesOp (text im) (p+16) 2 Loop.test = true
  branch : ∀ base, matchesOp (text im) (p+18) 6
    (.branch (.jcc .notEqual .b64 (pc base exit - pc base (p+24)))) = true
  endPos : p+24 ≤ im.code.size
  entry : target < im.code.size
  refund : exit < im.code.size

theorem Seen.invoke (h : Seen v (Native.invoke v.frame i first count) a () b)
    (slots : v.slots ≤ n/8)
    (entry : v.labels.labels[i]? = some (some target))
    (endAt : v.labels.labels[v.frame.exit]? = some (some exit)) :
    Execution.Window n first count ∧ CallBytes v.image a.code.size first target exit ∧
    b.code.size = a.code.size+24 := by
  unfold Native.invoke at h
  obtain ⟨_,_,space,rest⟩ := h.split (slot_t _) (by preserve)
  obtain ⟨_,_,idx,rest⟩ := rest.split (slot_t _) (by preserve)
  obtain ⟨_,_,head,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,call,rest⟩ := rest.split (rel_t _ _) (by preserve)
  obtain ⟨_,_,test,branch⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,room,same⟩ := space.slot
  obtain ⟨rfl,small,lt,pos⟩ := idx.slot
  obtain ⟨setup,p1⟩ := head.raw
  obtain ⟨edge,p2⟩ := call.rel
  obtain ⟨testOp,p3⟩ := test.raw
  change Seen v (Native.rel [0x0f,0x85] v.frame.exit) _ () _ at branch
  obtain ⟨jne,p4⟩ := branch.rel
  rw [pos,same] at setup p1
  rw [p1] at edge p2
  rw [p2] at testOp p3
  rw [p3] at jne p4
  have entryBound := edge.bound entry
  have exitBound := jne.bound endAt
  rw [text_size] at entryBound exitBound
  have finish : b.code.size = a.code.size+24 := p4
  have bound := branch.suffix.fits
  refine ⟨⟨by omega,by omega⟩,⟨?_,?_,edge.call entry,
    testOp.matches (by decide +kernel),jne.branch .notEqual endAt,
    by omega,entryBound,exitBound⟩,finish⟩
  · apply Slice.matches (xs := [0x4c,0x89,0xe7])
    · exact (show Slice _ _ ([0x4c,0x89,0xe7] ++ ([0x48,0x8d,0xb4,0x24] ++ word (8*first)))
        from setup).split.1
    · decide +kernel
  · have bytes := (show Slice _ _ ([0x4c,0x89,0xe7] ++
        ([0x48,0x8d,0xb4,0x24] ++ word (8*first))) from setup).split.2
    exact bytes.matches (by
      rw [List.map_append,Bytes.word_map (by omega),Link.loadVector,← asDisp small]
      exact Bytes.vector _)

#print axioms Seen.invoke

end LeanExe.X86.Native.Interval
