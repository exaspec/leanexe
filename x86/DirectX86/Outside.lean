module

public import DirectX86.Cells

/-! A frame rule for memory outside the scratch area. Keep arbitrary
permissions, including executable bytes and caller-owned data. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

structure Outside (X : Setting) (sp : U64) (n : Nat) (v w : MachineView) : Prop where
  kernel : w.kernel = v.kernel
  trace : w.trace = v.trace
  keep : ∀ {k : AccessKind} {p : Nat} {bytes : List Byte},
    PointsTo v.kernel.space X.footprint v.mem k p bytes →
    (p + bytes.length ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p) →
    PointsTo w.kernel.space X.footprint w.mem k p bytes

variable {X : Setting} {sp : U64} {n i start : Nat} {v w u : MachineView}
    {code : List Byte} {ws : Words}

theorem Outside.refl : Outside X sp n v v :=
  ⟨rfl, rfl, fun h _ => h⟩

theorem Outside.trans (f : Outside X sp n v w) (g : Outside X sp n w u) :
    Outside X sp n v u :=
  ⟨g.kernel.trans f.kernel, g.trace.trans f.trace, fun h sep => g.keep (f.keep h sep) sep⟩

theorem Cells.outside (c : Cells X start code sp n ws v) (lt : i < n) (x : UInt64) :
    Outside X sp n v (updated v sp i x) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k p bytes held sep
  refine held.store_outside c.apart ?_
  change p + bytes.length ≤ (addr sp i).toNat ∨ (addr sp i).toNat + 8 ≤ p
  rw [c.address lt]
  omega

def Keeps (a b : IntRegs) : Prop :=
  ∀ g, g ≠ Gpr.rax → g ≠ Gpr.rcx → b.gpr.get g = a.gpr.get g

theorem Keeps.trans {a b c : IntRegs} (f : Keeps a b) (g : Keeps b c) : Keeps a c :=
  fun i x y => (g i x y).trans (f i x y)

#print axioms Cells.outside
#print axioms Outside.trans

end LeanExe.X86.Slot
