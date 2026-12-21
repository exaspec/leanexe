module

public import DirectX86.RegisterRange
public import DirectX86.RegisterBytes

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c : Builder} {v : View} {op next : Build Unit} {xs ys : List UInt8}
    {k : Nat} {fn : Wasm.Function} {t : Runtime.Tree fn.numParams}

structure WritesBytes (op : Build Unit) (xs : List UInt8) : Prop where
  fixed : Stays body op
  slice : ∀ {v a b}, Seen v op a () b → Slice v.image a.code.size xs ∧
    b.code.size = a.code.size + xs.length

theorem WritesBytes.nil : WritesBytes (pure ()) [] := by
  refine ⟨Stays.ret _,?_⟩
  intro v a b seen
  obtain ⟨_,rfl⟩ := seen.pure
  exact ⟨⟨seen.suffix.fits,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩,rfl⟩

theorem WritesBytes.raw (xs : List UInt8) : WritesBytes (Native.raw xs) xs :=
  ⟨Stays.raw_t _,fun seen => seen.raw⟩

theorem WritesBytes.bind (head : WritesBytes op xs) (tail : WritesBytes next ys) :
    WritesBytes (op >>= fun _ => next) (xs ++ ys) := by
  refine ⟨Stays.bind head.fixed (fun _ => tail.fixed),?_⟩
  intro v a b seen
  obtain ⟨_,_,first,last⟩ := seen.split head.fixed (fun _ => tail.fixed)
  obtain ⟨left,p⟩ := head.slice first
  obtain ⟨right,q⟩ := tail.slice last
  rw [p] at right
  exact ⟨left.append right,by rw [q,p,List.length_append,Nat.add_assoc]⟩

theorem WritesBytes.loads (small : k ≤ 3) :
    WritesBytes (loadArgs k) ((assemble (Register.inputsCode k)).map UInt8.ofBitVec) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact nil.bind (nil.bind nil)
  · exact (raw [0x48,0x8b,0x3c,0x24]).bind (nil.bind nil)
  · exact (raw [0x48,0x8b,0x3c,0x24]).bind ((raw [0x48,0x8b,0x74,0x24,8]).bind nil)
  · exact (raw [0x48,0x8b,0x3c,0x24]).bind
      ((raw [0x48,0x8b,0x74,0x24,8]).bind (raw [0x48,0x8b,0x54,0x24,16]))

theorem WritesBytes.result (k : Nat) : WritesBytes (Native.saveA k) (Register.outputBytes k) := by
  refine ⟨Stays.saveA_t _,?_⟩
  intro v a b seen
  unfold Native.saveA at seen
  obtain ⟨_,_,slot,last⟩ := seen.split (Stays.slot_t _) (fun _ => Stays.raw_t _)
  obtain ⟨rfl,_,_,pos⟩ := slot.slot
  rw [← pos]
  exact last.raw

theorem Seen.planned (seen : Seen v (Interval.planned v.frame fn t) a () b)
    (small : fn.numParams ≤ 3) (locals : v.frame.locals = fn.params) :
    fn.numParams < v.slots ∧ Slice v.image a.code.size (Register.body t) ∧
      b.code.size = a.code.size + (Register.body t).length := by
  unfold Interval.planned at seen
  obtain ⟨_,_,slot,ops⟩ := seen.split (Stays.slot_t _) (fun _ => Stays.registers_t _ _)
  obtain ⟨_,_,room,pos⟩ := slot.slot
  rw [List.length_append] at room
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room,?_⟩
  have h := (WritesBytes.loads small).bind
    ((WritesBytes.raw (bodyBytes t)).bind (WritesBytes.result v.frame.locals.length))
  have ok := h.slice ops
  rw [pos,locals] at ok
  simp only [Register.body, assemble_append,List.map_append,List.append_assoc]
  exact ok

#print axioms Seen.planned

end LeanExe.X86.Native.Interval
