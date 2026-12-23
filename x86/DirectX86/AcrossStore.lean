module

public import DirectX86.StoreSpan

/-! Put arbitrary frame operations on either side of a guarded store. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

theorem across_store {α : Type} (m : Wasm.Module) (st : Wasm.Store α)
    {n i k l delta : Nat} {ws us vs : Words} {one two three fault : List UInt8} {a off : UInt32}
    (left : Interval n ws us one k)
    (store : Writes two fault i off delta) (len : two.length = 55)
    (right : Interval n us vs three l)
    (lt : i+1 < n) (index : us i = a.toUInt64) (fits : st.mem.pages ≤ 65536)
    (safe : a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536) (old : U64) :
    Changes n ws vs (one ++ two ++ three) (l+12+k) (sum a off) st.mem.pages
      old (us (i+1)).toBitVec (one.length+40+delta) := by
  intro X start sp r v pre post base code init data room
  simp only [code, List.map_append, List.append_assoc] at init data ⊢
  refine (left X start sp r v pre
    (two.map UInt8.toBitVec ++ (three.map UInt8.toBitVec ++ post)) init).bind ?_
  rintro b w ⟨atB, regs, out⟩
  have place := data.keep (b := b) (fun g p q _ => regs g p q) out
  have run := (store m 0 st {} ⟨[],[],[]⟩ [] a (us (i+1)) fits).2 (X := X) (r := b) (v := w)
    (start := start) (sp := sp) (ws := us) (n := n)
    (pre ++ one.map UInt8.toBitVec) (three.map UInt8.toBitVec ++ post)
  simp only [List.append_assoc, List.length_append, List.length_map] at run place
  refine (run atB lt index trivial place.count (by omega)).2 (Nat.not_lt.mpr safe) place.dest |>.bind ?_
  rintro c u ⟨atC, saved, stored⟩
  have done := right X start sp c u (pre ++ one.map UInt8.toBitVec ++ two.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, len, Nat.add_assoc] at done atC ⊢
  refine (done atC).mono ?_
  rintro d t ⟨atD, kept, last⟩
  exact ⟨atD, fun g h j q => (kept g h j).trans ((saved g h j q).trans (regs g h j)),
    w, u, out, stored, last⟩

#print axioms across_store

end LeanExe.X86.Bounds
