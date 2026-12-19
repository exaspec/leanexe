module

public import DirectX86.CallThrough

/-! Pass a slice of the caller frame as an argument vector. After a
successful call recover the whole caller frame with one word replaced. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def fromSlot (ws : Words) (slot : Nat) : Words := fun i => ws (slot+i)

theorem Cells.vector {X : Setting} {start n slot m : Nat} {code : List Byte} {sp : U64}
    {ws : Words} {v : MachineView} (h : Cells X start code sp n ws v)
    (space : 0 < m) (fits : slot+m ≤ n) :
    Cells X start code (addr sp slot) m (fromSlot ws slot) v := by
  have ptr := h.address (i := slot) (by omega)
  have limits := h.limits (i := slot) (by omega)
  have := h.room
  refine ⟨h.apart, h.before.trans (by omega), limits.1, by omega, h.text, ?_⟩
  intro i lt k access
  have word := h.data (slot+i) (by omega) k access
  have location : (addr (addr sp slot) i).toNat = (addr sp (slot+i)).toNat := by
    unfold addr disp Bits.ofNat
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rw [location]
  exact word

#print axioms Cells.vector

end LeanExe.X86.Slot

namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem Returned.frame {X : Setting} {a b : IntRegs} {v w : MachineView}
    {next p balance low : U64} {args ws : Words} {m n start slot : Nat}
    {code : List Byte} {y : UInt64}
    (h : Returned X a v next p (addr (a.gpr.get .rsp) slot) balance low m args y b w)
    (old : Cells X start code (a.gpr.get .rsp) n ws v)
    (index : slot < n) (space : 0 < m)
    (text : start + code.length ≤ low.toNat) (field : start + code.length ≤ p.toNat)
    (disjoint : p.toNat+8 ≤ (a.gpr.get .rsp).toNat ∨
      (a.gpr.get .rsp).toNat + 8*n ≤ p.toNat) :
    Cells X start code (b.gpr.get .rsp) n (put ws slot y) w := by
  obtain ⟨_, rsp, _, _, _, _, kernel, _, _, data, preserve⟩ := h
  rw [rsp]
  have ptr := old.address index
  have before := old.before
  refine ⟨by rw [kernel]; exact old.apart, old.before, old.aligned, old.room,
    preserve old.text (.inl text) (.inl field) (.inl (by omega)), ?_⟩
  intro i lt k access
  by_cases same : i = slot
  · subst i
    have word := data 0 space k access
    simpa [put] using word
  rw [put, ite_eq_right same]
  have loc := old.address lt
  refine preserve (old.data i lt k access) (.inr (by omega)) ?_ ?_
  · change (addr _ i).toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ (addr _ i).toNat
    omega
  · change (addr _ i).toNat + 8 ≤ (addr _ slot).toNat ∨ (addr _ slot).toNat + 8 ≤ (addr _ i).toNat
    omega

#print axioms Returned.frame

end LeanExe.X86.Link
