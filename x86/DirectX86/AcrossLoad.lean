module

public import DirectX86.LoadRun

/-! Compose arbitrary stack intervals on both sides of an in-bounds
linear-memory load. Mapped data must be outside the operand frame. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def Separate (sp : U64) (n : Nat) (p : U64) : Prop :=
  p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat

def External (X : Setting) (v : MachineView) (ctx offset sp : U64) (n pages : Nat)
    (word : UInt64) : Prop :=
  Readable X v (ctx+8) (BitVec.ofNat 64 pages) ∧ Separate sp n (ctx+8) ∧
  Separate sp n ctx ∧ ∃ base, Readable X v ctx base ∧ Separate sp n (offset+base) ∧
    Readable X v (offset+base) word.toBitVec

theorem Readable.keep {X : Setting} {v w : MachineView} {p word sp : U64} {n : Nat}
    (h : Readable X v p word) (same : Outside X sp n v w) (sep : Separate sp n p) :
    Readable X w p word :=
  ⟨h.1, h.2.1, same.keep h.2.2 sep⟩

theorem External.keep {X : Setting} {v w : MachineView} {r b : IntRegs} {offset sp : U64}
    {n pages : Nat} {word : UInt64}
    (h : External X v (r.gpr.get .r12) offset sp n pages word)
    (regs : Keeps r b) (same : Outside X sp n v w) :
    PageCount X b w pages ∧ Mapped X w (b.gpr.get .r12) offset word := by
  obtain ⟨count, sepCount, sepCtx, base, ptr, sepWord, val⟩ := h
  have cnt := count.keep same sepCount
  rw [regs .r12 (by decide) (by decide)]
  refine ⟨?_, base, ptr.keep same sepCtx, val.keep same sepWord⟩
  constructor <;> rw [regs .r12 (by decide) (by decide)]
  · exact cnt.1
  · exact cnt.2.1
  · exact cnt.2.2

def Reads (n : Nat) (ws us : Words) (bytes : List UInt8) (steps : Nat) (offset : U64)
    (pages : Nat) (word : UInt64) (handler : Nat) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    At X start code sp n ws pre.length r v →
    External X v (r.gpr.get .r12) offset sp n pages word →
    start + pre.length + handler + 20 < 2^47 →
    Reaches X (fun b w => At X start code sp n us (pre.length+bytes.length) b w ∧
      preserve r b ∧ Outside X sp n v w) steps r v

theorem across {α : Type} (m : Wasm.Module) (st : Wasm.Store α)
    {n i k l delta : Nat} {ws us vs : Words} {one two three fault : List UInt8} {a off : UInt32}
    (left : Interval n ws us one k)
    (load : Runs two fault i off delta) (len : two.length = 55)
    (right : Interval n (put us i (st.mem.read64 (a+off))) vs three l)
    (lt : i < n) (index : us i = a.toUInt64) (fits : st.mem.pages ≤ 65536)
    (safe : a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536) :
    Reads n ws vs (one ++ two ++ three) (l+12+k) (sum a off) st.mem.pages
      (st.mem.read64 (a+off)) (one.length+40+delta) := by
  intro X start sp r v pre post code init data room
  simp only [code, List.map_append, List.append_assoc] at init ⊢
  refine (left X start sp r v pre
    (two.map UInt8.toBitVec ++ (three.map UInt8.toBitVec ++ post)) init).bind ?_
  rintro b w ⟨atB, regs, out⟩
  obtain ⟨cnt, word⟩ := data.keep regs out
  have run := (load m 0 st {} ⟨[],[],[]⟩ [] a fits).2 (X := X) (r := b) (v := w)
    (start := start) (sp := sp) (ws := us) (n := n)
    (pre ++ one.map UInt8.toBitVec) (three.map UInt8.toBitVec ++ post)
  simp only [List.append_assoc, List.length_append, List.length_map] at run
  refine (run atB lt index cnt (by omega)).2 (Nat.not_lt.mpr safe) word |>.bind ?_
  rintro c u ⟨atC, saved, out'⟩
  have done := right X start sp c u (pre ++ one.map UInt8.toBitVec ++ two.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, len, Nat.add_assoc] at done atC ⊢
  refine (done atC).mono ?_
  rintro d t ⟨atD, kept, out''⟩
  exact ⟨atD, fun g h j q => (kept g h j).trans ((saved g h j q).trans (regs g h j)),
    out.trans (out'.trans out'')⟩

#print axioms across

end LeanExe.X86.Bounds
