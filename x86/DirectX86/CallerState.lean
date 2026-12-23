module

public import DirectX86.Outside

/-! System V nonvolatile registers other than RSP, R12 and R13.
The frame contract handles those three separately. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def Protected (g : Gpr) : Prop :=
  g = .rbx ∨ g = .rbp ∨ g = .r14 ∨ g = .r15

def Retains (a b : IntRegs) : Prop :=
  ∀ g, Protected g → b.gpr.get g = a.gpr.get g

theorem Retains.refl {a : IntRegs} : Retains a a := fun _ _ => rfl

theorem Retains.trans {a b c : IntRegs} (f : Retains a b) (g : Retains b c) :
    Retains a c := fun r h => (g r h).trans (f r h)

theorem Keeps.retains {a b : IntRegs} (h : Keeps a b) : Retains a b := by
  rintro g (rfl | rfl | rfl | rfl) <;> exact h _ (by decide) (by decide)

/-- Any old permission or observation away from the active stack,
the budget field and the result word survives a successful call. -/
def CallerMemory (X : Setting) (low sp p q : U64) (v w : MachineView) : Prop :=
  ∀ {access : AccessKind} {atByte : Nat} {bytes : List Byte},
    PointsTo v.kernel.space X.footprint v.mem access atByte bytes →
    (atByte + bytes.length ≤ low.toNat ∨ sp.toNat + 16 ≤ atByte) →
    (atByte + bytes.length ≤ p.toNat ∨ p.toNat + 8 ≤ atByte) →
    (atByte + bytes.length ≤ q.toNat ∨ q.toNat + 8 ≤ atByte) →
    PointsTo w.kernel.space X.footprint w.mem access atByte bytes

#print axioms Keeps.retains

end LeanExe.X86.Slot
