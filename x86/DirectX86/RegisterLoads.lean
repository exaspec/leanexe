module

public import DirectX86.RegisterCode
public import DirectX86.RegisterBytes
public import DirectX86.CallerState

/-! Load up to three parameters from the local frame into the registers
expected by an open expression. The source vector is in argument order. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

theorem inputsEncoded {k : Nat} (small : k ≤ 3) : (inputsCode k).all encodes = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

theorem target_ne {u k : Nat} (lt : u < k) (small : k < 3) : target u ≠ target k := by
  have : (k = 1 ∧ u = 0) ∨ (k = 2 ∧ u = 0) ∨ (k = 2 ∧ u = 1) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

variable {bytes : List Byte} {i j start n k : Nat} {a : IntRegs} {v : MachineView}
    {sp : U64} {ws : Words} {X : Setting}

theorem loads (small : k ≤ 3) (room : k ≤ n)
    (enc : Span bytes i j (inputsCode k)) (cells : Cells X start bytes sp n ws v)
    (rip : a.rip = pc start i) (rsp : a.gpr.get .rsp = sp) :
    Reaches X (fun b w => w = v ∧ b.rip = pc start j ∧ b.gpr.get .rsp = sp ∧
      b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
      b.flags.df = a.flags.df ∧ Retains a b ∧ ∀ u, u < k → b.gpr.get (target u) = (ws u).toBitVec) k a v := by
  induction k generalizing j with
  | zero =>
    rw [Reaches, enc.after]
    exact ⟨rfl, rip, rsp, rfl, rfl, rfl, .refl, fun u h => False.elim (by omega)⟩
  | succ k ih =>
    rw [inputsCode] at enc
    obtain ⟨mid, pre, op⟩ := enc.split
    obtain ⟨len, rfl, ins⟩ := op.one
    have lt : k < n := room
    obtain ⟨align, low⟩ := cells.limits lt
    have old := cells.data k lt .read (.inl rfl)
    have fixed : target k ≠ .rsp ∧ target k ≠ .r12 ∧ target k ≠ .r13 := by
      unfold target
      split <;> decide
    rw [Nat.add_comm k 1]
    refine (ih (by omega) (by omega) pre).bind ?_
    rintro b _ ⟨rfl, atOp, stack, ctx, out, df, quiet, saved⟩
    refine Dispatch.next cells.text cells.low ins atOp fun _ _ _ plain restarts =>
      loadWord (value := (ws k).toBitVec) plain restarts (by rw [stack]; rfl) align low old ?_
    rw [Reaches]
    refine ⟨rfl, rfl, ?_, ?_, ?_, df, ?_, ?_⟩
    · simp [IntRegs.set, Table.get_set, Ne.symm fixed.1, stack]
    · simp [IntRegs.set, Table.get_set, Ne.symm fixed.2.1, ctx]
    · simp [IntRegs.set, Table.get_set, Ne.symm fixed.2.2, out]
    · intro r hr
      have ne : r ≠ target k := by
        rcases hr with rfl | rfl | rfl | rfl <;> unfold target <;> split <;> decide
      simp [IntRegs.set, Table.get_set, ne, quiet r hr]
    intro u bound
    by_cases eq : u = k
    · subst u; simp [IntRegs.set, Table.get_set]
    · have before : u < k := by omega
      simp [IntRegs.set, Table.get_set, target_ne before small, saved u before]

#print axioms loads

end LeanExe.X86.Register
