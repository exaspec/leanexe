module

public import DirectX86.StoreRun

/-! A single aligned heap update surrounded by arbitrary frame accesses.
Keep the pre- and post-store views for subsequent separation arguments. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Slot LeanExe.X86.Dispatch

structure Place (X : Setting) (r : IntRegs) (v : MachineView) (sp : U64)
    (n start length pages : Nat) (offset base old : U64) : Prop where
  count : PageCount X r v pages
  sepCount : Separate sp n (r.gpr.get .r12 + 8)
  sepBase : Separate sp n (r.gpr.get .r12)
  dest : Destination X v (r.gpr.get .r12) offset sp n start length base old

def Update (X : Setting) (sp : U64) (n : Nat) (p val : U64) (v w : MachineView) : Prop :=
  ∃ u t, Outside X sp n v u ∧ Stored X p val u t ∧ Outside X sp n t w

variable {X : Setting} {sp offset base old p val : U64} {n start length pages : Nat}
  {r b : IntRegs} {v w : MachineView}

theorem Writable.keep (h : Writable X v p val) (out : Outside X sp n v w)
    (sep : Separate sp n p) : Writable X w p val :=
  ⟨h.1.keep out sep, out.keep h.2 sep⟩

theorem Place.keep (place : Place X r v sp n start length pages offset base old)
    (regs : preserve r b) (out : Outside X sp n v w) :
    Place X b w sp n start length pages offset base old := by
  obtain ⟨count, sepCount, sepBase, ptr, data, frame, text⟩ := place
  have eq := regs .r12 (by decide) (by decide) (by decide)
  refine ⟨?_, by rw [eq]; exact sepCount, by rw [eq]; exact sepBase, ?_⟩
  · constructor <;> rw [eq]
    · exact count.align
    · exact count.low
    · exact out.keep count.held sepCount
  · rw [eq]
    exact ⟨ptr.keep out sepBase, data.keep out frame, frame, text⟩

theorem Update.word (h : Update X sp n p val v w) (sep : Separate sp n p) :
    Writable X w p val := by
  obtain ⟨_, _, _, stored, out⟩ := h
  exact stored.data.keep out sep

theorem Update.keep (h : Update X sp n p val v w) {k : AccessKind} {addr : Nat} {bytes : List Byte}
    (data : PointsTo v.kernel.space X.footprint v.mem k addr bytes)
    (frame : addr + bytes.length ≤ sp.toNat ∨ sp.toNat + 8*n ≤ addr)
    (heap : addr + bytes.length ≤ p.toNat ∨ p.toNat + 8 ≤ addr) :
    PointsTo w.kernel.space X.footprint w.mem k addr bytes := by
  obtain ⟨_, _, before, stored, after⟩ := h
  exact after.keep (stored.outside.keep (before.keep data frame) heap) frame

def Changes (n : Nat) (ws us : Words) (bytes : List UInt8) (steps : Nat) (offset : U64)
    (pages : Nat) (old val : U64) (handler : Nat) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte) (base : U64),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    At X start code sp n ws pre.length r v →
    Place X r v sp n start code.length pages offset base old →
    start + pre.length + handler + 20 < 2^47 →
    Reaches X (fun b w => At X start code sp n us (pre.length+bytes.length) b w ∧
      preserve r b ∧ Update X sp n (offset+base) val v w) steps r v

#print axioms Place.keep
#print axioms Update.word
#print axioms Update.keep

end LeanExe.X86.Bounds
