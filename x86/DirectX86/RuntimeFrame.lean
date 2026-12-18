module

public import DirectX86.RuntimeCode

@[expose] public section

open X86 X86.Demo X86.User

namespace LeanExe.X86.Runtime

abbrev Registers := Table Gpr U64

/-- Every non-scratch general-purpose register keeps its entry value.
RSP is tracked separately against the list of live stack words. -/
def Kept (initial current : Registers) : Prop :=
  ∀ r : Gpr, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → r ≠ .rsp → current.get r = initial.get r

variable {initial g : Registers} {x : U64}

theorem Kept.refl (g : Registers) : Kept g g := fun _ _ _ _ _ => rfl

theorem Kept.rax (h : Kept initial g) : Kept initial (g.set .rax x) := by
  intro r a c t s
  rw [Table.get_set, ite_eq_right (by simpa using a)]
  exact h r a c t s

theorem Kept.rcx (h : Kept initial g) : Kept initial (g.set .rcx x) := by
  intro r a c t s
  rw [Table.get_set, ite_eq_right (by simpa using c)]
  exact h r a c t s

theorem Kept.r8 (h : Kept initial g) : Kept initial (g.set .r8 x) := by
  intro r a c t s
  rw [Table.get_set, ite_eq_right (by simpa using t)]
  exact h r a c t s

theorem Kept.rsp (h : Kept initial g) : Kept initial (g.set .rsp x) := by
  intro r a c t s
  rw [Table.get_set, ite_eq_right (by simpa using s)]
  exact h r a c t s

theorem Kept.input {n : Nat} (h : Kept initial g) (i : Fin n) :
    g.get (reg i) = initial.get (reg i) := by
  unfold reg
  split <;> exact h _ (by decide) (by decide) (by decide) (by decide)

end LeanExe.X86.Runtime
