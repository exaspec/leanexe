module

public import DirectX86.SlotPair

/-! An arbitrary finite vector of addressable frame slots. Preserve the
executable interval and all other words across an aligned write. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

abbrev Words := Nat → UInt64

def put (ws : Words) (i : Nat) (x : UInt64) : Words :=
  fun j => if j = i then x else ws j

def addr (sp : U64) (i : Nat) := sp + disp i

structure Cells (X : Setting) (start : Nat) (code : List Byte) (sp : U64)
    (n : Nat) (ws : Words) (v : MachineView) : Prop where
  apart : v.kernel.space.Apart
  before : start + code.length ≤ sp.toNat
  aligned : sp.toNat % 8 = 0
  room : sp.toNat + 8*n < 2^47
  text : PointsTo v.kernel.space X.footprint v.mem .execute start code
  data : ∀ i, i < n → ∀ k : AccessKind, k = .read ∨ k = .write →
    PointsTo v.kernel.space X.footprint v.mem k (addr sp i).toNat (Bits.toBytes (ws i).toBitVec)

variable {X : Setting} {start n i : Nat} {code : List Byte} {sp : U64} {ws : Words}
  {v : MachineView}

theorem Cells.address (h : Cells X start code sp n ws v) (lt : i < n) :
    (addr sp i).toNat = sp.toNat + 8*i := by
  have room := h.room
  change BitVec.toNat sp + 8*n < 2^47 at room
  simp [addr, disp, Bits.ofNat, BitVec.toNat_add]
  omega

theorem Cells.limits (h : Cells X start code sp n ws v) (lt : i < n) :
    (addr sp i).toNat % 8 = 0 ∧ (addr sp i).toNat < 2^47 := by
  rw [h.address lt]
  have := h.aligned
  have := h.room
  omega

theorem Cells.low (h : Cells X start code sp n ws v) : start + code.length < 2^47 := by
  have := h.before
  have := h.room
  omega

def updated (v : MachineView) (sp : U64) (i : Nat) (x : UInt64) : MachineView :=
  { v with mem := v.kernel.space.store v.mem (addr sp i).toNat (Bits.toBytes x.toBitVec) }

theorem Cells.update (h : Cells X start code sp n ws v) (lt : i < n) (x : UInt64) :
    Cells X start code sp n (put ws i x) (updated v sp i x) := by
  refine ⟨h.apart, h.before, h.aligned, h.room, ?_, ?_⟩
  · have below : start + code.length ≤ (addr sp i).toNat := by
      rw [h.address lt]
      exact Nat.le_trans h.before (Nat.le_add_right _ _)
    exact h.text.store_outside h.apart (.inl below)
  intro j hj kind access
  have data := h.data j hj kind access
  by_cases eq : j = i
  · subst j
    have written := data.store (bytes := Bits.toBytes x.toBitVec)
      (h.data i lt .write (.inr rfl)) h.apart (Nat.le_refl _)
    rw [show (Bits.toBytes x.toBitVec).length = 8 by rfl,
      show (Bits.toBytes (ws i).toBitVec).drop 8 = [] by rfl, List.append_nil] at written
    rw [put, ite_eq_left (Eq.refl i)]
    exact written
  · rw [put, ite_eq_right eq]
    refine data.store_outside h.apart ?_
    change (addr sp j).toNat + 8 ≤ (addr sp i).toNat ∨ (addr sp i).toNat + 8 ≤ (addr sp j).toNat
    rw [h.address lt, h.address hj]
    omega

#print axioms Cells.update

end LeanExe.X86.Slot
