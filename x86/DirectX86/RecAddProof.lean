module

public import DirectX86.RecAdd
public import DirectX86.ControlCycle

/-! The caller keeps x underneath the recursive arguments. Use the
callee's continuation equality before evaluating the addition. -/

@[expose] public section

namespace LeanExe.X86.RecAdd
open Wasm LeanExe.X86.Native.Control LeanExe.X86.Link LeanExe.X86.Slot
open MulLoop (state)

theorem recursive_path : recursive source fn = true := by decide +kernel

variable {α : Type} (st : Store α) (host : HostEnv α)

theorem body (fuel : Nat) (n x acc : UInt64)
    (next : n ≠ 0 → Wasm.run fuel source 0 st [.i64 acc, .i64 x, .i64 (n-1)] host =
      .Success [.i64 (acc+(n-1)*x)] st) :
    Wasm.run (fuel+2) source 0 st [.i64 acc, .i64 x, .i64 n] host =
      .Success [.i64 (acc+n*x)] st := by
  rw [run_def (f := fn) (by rfl) (by rfl)]
  change finish _ _ _ fn _ (exec _ _ _ (state n x acc) fn.body _) = _
  have step : exec (fuel+2) source st (state n x acc) fn.body host =
      .Fallthrough st ⟨[.i64 n, .i64 x, .i64 (acc+n*x)], [], [.i64 (acc+n*x)]⟩ := by
    change exec _ _ _ _ [.constI64 0, .localGet 0, .geUI64, .iff 0 0 [] (more 0),
      .localGet 2] _ = _
    by_cases zero : n = 0
    · subst n
      simp [state, exec, execOne.eq_def, Locals.get]
    · have call := run_append_of_success (f := fn) (by rfl) (by rfl)
        (by rfl) (next zero) [.i64 x]
      simp only [List.cons_append, List.nil_append] at call
      have eq : x+(acc+(n-1)*x) = acc+n*x := by
        rw [UInt64.add_comm x, UInt64.add_assoc, UInt64.sub_mul, UInt64.one_mul,
          UInt64.sub_add_cancel]
      simp [state, exec, execOne.eq_def, Locals.get, Locals.set?, zero, more, call, eq]
  rw [step]
  rfl

theorem run (fuel k : Nat) (n x acc : UInt64) (room : n.toNat ≤ k) :
    Wasm.run (fuel+2*k+2) source 0 st [.i64 acc, .i64 x, .i64 n] host =
      .Success [.i64 (acc+n*x)] st := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero room)
    exact body st host _ _ _ _ (fun h => False.elim (h hn))
  | succ k ih =>
    apply body
    intro hn
    have nz : n.toNat ≠ 0 := fun h => hn (UInt64.toNat_inj.mp h)
    have hp : (1 : UInt64) ≤ n := show 1 ≤ n.toNat by omega
    rw [show fuel+2*(k+1) = fuel+2*k+2 by omega]
    apply ih
    rw [UInt64.toNat_sub_of_le _ _ hp]
    change n.toNat - 1 ≤ k
    omega

def answer (ws : Words) : UInt64 := ws 2 + ws 0 * ws 1

theorem result (ws : Words) : WordResult source 0 3 ws (answer ws) :=
  ⟨2*(ws 0).toNat+1, fun fuel s env => run s env fuel _ (ws 0) (ws 1) (ws 2) (Nat.le_refl _)⟩

#print axioms recursive_path
#print axioms body
#print axioms run
#print axioms result

end LeanExe.X86.RecAdd
