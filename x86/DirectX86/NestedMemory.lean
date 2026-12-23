module

public import DirectX86.CallerInput

/-! A non-leaf body may touch the budget field as well as its own
slots and descendant stack frames. Carry both exclusions together. -/

@[expose] public section

open X86 X86.Demo X86.User
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

structure NestedMemory (X : Setting) (low : U64) (top : Nat) (p : U64)
    (v w : MachineView) : Prop where
  kernel : w.kernel = v.kernel
  trace : w.trace = v.trace
  keep : ∀ {access : AccessKind} {loc : Nat} {bytes : List Byte},
    PointsTo v.kernel.space X.footprint v.mem access loc bytes →
    (loc + bytes.length ≤ low.toNat ∨ top ≤ loc) →
    (loc + bytes.length ≤ p.toNat ∨ p.toNat + 8 ≤ loc) →
    PointsTo w.kernel.space X.footprint w.mem access loc bytes

variable {X : Setting} {low sp p q balance : U64} {top n m start : Nat}
    {v w u : MachineView} {code : List Byte} {ws : Words}

theorem NestedMemory.pre (h : NestedMemory X low top p w u)
    (before : Outside X sp n v w) (lo : low.toNat ≤ sp.toNat) (hi : sp.toNat + 8*n ≤ top) :
    NestedMemory X low top p v u := by
  refine ⟨h.kernel.trans before.kernel, h.trace.trans before.trace, ?_⟩
  intro k l bs held range field
  exact h.keep (before.keep held (by omega)) range field

theorem NestedMemory.post (h : NestedMemory X low top p v w)
    (after : Outside X sp n w u) (lo : low.toNat ≤ sp.toNat) (hi : sp.toNat + 8*n ≤ top) :
    NestedMemory X low top p v u := by
  refine ⟨after.kernel.trans h.kernel, after.trace.trans h.trace, ?_⟩
  intro k l bs held range field
  exact after.keep (h.keep held range field) (by omega)

theorem NestedMemory.cells (h : NestedMemory X low top p v w)
    (old : Cells X start code q m ws v)
    (text : start + code.length ≤ low.toNat) (budget : start + code.length ≤ p.toNat)
    (sep : q.toNat + 8*m ≤ low.toNat ∨ top ≤ q.toNat)
    (field : q.toNat + 8*m ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    Cells X start code q m ws w := by
  refine ⟨by rw [h.kernel]; exact old.apart, old.before, old.aligned, old.room,
    h.keep old.text (.inl text) (.inl budget), ?_⟩
  intro i lt k access
  refine h.keep (old.data i lt k access) ?_ ?_
  · change (addr q i).toNat + 8 ≤ low.toNat ∨ top ≤ (addr q i).toNat
    rw [old.address lt]
    omega
  · change (addr q i).toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ (addr q i).toNat
    rw [old.address lt]
    omega

#print axioms NestedMemory.pre
#print axioms NestedMemory.post
#print axioms NestedMemory.cells

end LeanExe.X86.Slot

namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem PreparedCall.below {X : Setting} {a : IntRegs} {v : MachineView}
    {exe : Disk} {pos len size n target m slot : Nat}
    {sp frame p balance q : U64} {saves args scratch : Words}
    (ready : PreparedCall exe pos len size n X (prepare a slot) v target m sp frame p
      q balance saves args scratch) : frame.toNat ≤ (a.gpr.get .rsp).toNat := by
  have top : a.gpr.get .rsp = sp + 24 := by simpa [prepare, Table.get_set] using ready.rsp
  have room := ready.saves.room
  have stack := ready.stack
  change BitVec.toNat frame + 8*n ≤ BitVec.toNat sp at stack
  change BitVec.toNat sp + 8*3 < 2^47 at room
  change BitVec.toNat frame ≤ BitVec.toNat (a.gpr.get .rsp)
  rw [top]
  simp [BitVec.toNat_add]
  omega

#print axioms PreparedCall.below

theorem Returned.nested {X : Setting} {a b : IntRegs} {v w : MachineView}
    {next p balance low : U64} {args ws : Words} {m n start slot : Nat}
    {code : List Byte} {y : UInt64}
    (h : Returned X a v next p (addr (a.gpr.get .rsp) slot) balance low m args y b w)
    (old : Cells X start code (a.gpr.get .rsp) n ws v)
    (index : slot < n) (below : low.toNat ≤ (a.gpr.get .rsp).toNat) :
    NestedMemory X low ((a.gpr.get .rsp).toNat + 8*n) p v w := by
  obtain ⟨_, _, _, _, _, _, kernel, trace, _, _, preserve⟩ := h
  refine ⟨kernel, trace, ?_⟩
  intro k l bs held range field
  have := old.address index
  exact preserve held (by omega) field (by omega)

#print axioms Returned.nested

end LeanExe.X86.Link
