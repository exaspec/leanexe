module

public import DirectX86.AcrossLoad

/-! Compose both ends of a guarded read with ordinary frame operations.
The environment continues to own the context and data being read. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

variable {X : Setting} {sp offset : U64} {n pages k j handler : Nat}
  {word : UInt64} {ws us ts : Words} {one two : List UInt8}

theorem External.frame {r b : IntRegs} {v w : MachineView}
    (h : External X v (r.gpr.get .r12) offset sp n pages word)
    (regs : preserve r b) (out : Outside X sp n v w) :
    External X w (b.gpr.get .r12) offset sp n pages word := by
  obtain ⟨count, sepCount, sepCtx, base, ptr, sepWord, data⟩ := h
  rw [regs .r12 (by decide) (by decide) (by decide)]
  exact ⟨count.keep out sepCount, sepCount, sepCtx, base, ptr.keep out sepCtx, sepWord,
    data.keep out sepWord⟩

theorem Reads.prepend (h : Reads n us ts two k offset pages word handler)
    (start : Interval n ws us one j) :
    Reads n ws ts (one ++ two) (k+j) offset pages word (one.length+handler) := by
  intro X base sp r v pre post code init data room
  simp only [code, List.map_append, List.append_assoc] at init ⊢
  refine (start X base sp r v pre (two.map UInt8.toBitVec ++ post) init).bind ?_
  rintro b w ⟨atB, regs, out⟩
  have next := h X base sp b w (pre ++ one.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, Nat.add_assoc] at next ⊢
  have ext := data.frame (b := b) (fun g a c _ => regs g a c) out
  refine (next atB ext (by omega)).mono ?_
  rintro d u ⟨atD, saved, same⟩
  exact ⟨atD, fun g a c e => (saved g a c e).trans (regs g a c), out.trans same⟩

theorem Reads.append (h : Reads n ws us one k offset pages word handler)
    (finish : Interval n us ts two j) :
    Reads n ws ts (one ++ two) (j+k) offset pages word handler := by
  intro X base sp r v pre post code init data room
  simp only [code, List.map_append, List.append_assoc] at init ⊢
  refine (h X base sp r v pre (two.map UInt8.toBitVec ++ post) init data room).bind ?_
  rintro b w ⟨atB, regs, out⟩
  have next := finish X base sp b w (pre ++ one.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, Nat.add_assoc] at next ⊢
  refine (next atB).mono ?_
  rintro d u ⟨atD, saved, same⟩
  exact ⟨atD, fun g a c e => (saved g a c).trans (regs g a c e), out.trans same⟩

#print axioms External.frame
#print axioms Reads.prepend
#print axioms Reads.append

end LeanExe.X86.Bounds
