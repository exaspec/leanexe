module

public import DirectX86.ControlObject

/-! Multiply-add by repeated addition. The second operand is kept across
an input-dependent number of trips around an actual native back edge. -/

@[expose] public section

namespace LeanExe.X86.MulLoop
open Wasm LeanExe.X86.Native.Control

def guardCode : Program := [.constI64 0, .localGet 0]

def update : Program :=
  [.localGet 2, .localGet 1, .addI64, .localSet 2,
    .localGet 0, .constI64 1, .subI64, .localSet 0]

def region : Region := .loop guardCode update
def suffix : Program := [.localGet 2]

def fn : Function :=
  { params := [.i64, .i64, .i64], results := [.i64], typeIdx := some 0
    body := region.program ++ suffix }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"mulLoop", 0⟩] }

theorem native_path : Native.selected source 0 3 = none := by rfl

def state (n x acc : UInt64) : Locals := ⟨[.i64 n, .i64 x, .i64 acc], [], []⟩

variable {α : Type} (st : Store α) (host : HostEnv α)

theorem tick (fuel : Nat) (n x acc : UInt64) :
    exec (fuel+1) source st (state n x acc) (cycleBody guardCode update) host =
      if n = 0 then .Break 1 st (state n x acc)
      else .Break 0 st (state (n-1) x (acc+x)) := by
  simp only [cycleBody, Condition.op, Relation.op, guardCode, update, List.cons_append, List.nil_append, exec, execOne.eq_def,
    state, Locals.get, Locals.set?]
  by_cases h : n = 0 <;> simp [h]

theorem iterations_of_tick {m : Module} {step : Program} (extra : Nat)
    (advance : ∀ (fuel : Nat) (n x acc : UInt64),
      exec (extra+fuel+1) m st (state n x acc) (cycleBody guardCode step) host =
        if n = 0 then .Break 1 st (state n x acc)
        else .Break 0 st (state (n-1) x (acc+x)))
    (fuel : Nat) (n x acc : UInt64) (room : n.toNat ≤ fuel) :
    execOne (extra+fuel+2) m st (state n x acc) (cycle guardCode step) host =
      .Break 0 st (state 0 x (acc + n*x)) := by
  induction fuel generalizing n acc with
  | zero =>
    have hn : n = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero room)
    subst n
    unfold cycle
    rw [execOne.eq_def]
    simp only [advance 0, ite_true, UInt64.zero_mul, UInt64.add_zero]
  | succ f ih =>
    unfold cycle
    rw [execOne.eq_def]
    by_cases hn : n = 0
    · subst n
      simp only [advance, ite_true, UInt64.zero_mul, UInt64.add_zero]
    · have smaller : (n-1).toNat ≤ f := by
        have nz : n.toNat ≠ 0 := fun h => hn (UInt64.toNat_inj.mp h)
        have hp : (1 : UInt64) ≤ n := show 1 ≤ n.toNat by omega
        rw [UInt64.toNat_sub_of_le _ _ hp]
        change n.toNat - 1 ≤ f
        omega
      have eq : acc+x + (n-1)*x = acc+n*x := by
        rw [UInt64.sub_mul, UInt64.one_mul, UInt64.add_assoc, UInt64.add_comm x,
          UInt64.sub_add_cancel]
      simp only [advance, ite_eq_right hn]
      rw [← eq]
      exact ih _ _ smaller

theorem iterations (fuel : Nat) (n x acc : UInt64) (room : n.toNat ≤ fuel) :
    execOne (fuel+2) source st (state n x acc) (cycle guardCode update) host =
      .Break 0 st (state 0 x (acc + n*x)) := by
  simpa only [Nat.zero_add] using iterations_of_tick st host (step := update)
    (m := source) 0 (by simpa only [Nat.zero_add] using tick st host) fuel n x acc room

theorem run (fuel : Nat) (n x acc : UInt64) (room : n.toNat ≤ fuel) :
    Wasm.run (fuel+3) source 0 st [.i64 acc, .i64 x, .i64 n] host =
      .Success [.i64 (acc+n*x)] st := by
  have body : execOne (fuel+3) source st (state n x acc) (whileLT guardCode update) host =
      .Fallthrough st (state 0 x (acc+n*x)) := by
    unfold whileLT
    rw [execOne.eq_def]
    simp only [exec, iterations st host fuel n x acc room]
    rfl
  have result : exec (fuel+3) source st (state n x acc) fn.body host =
      .Fallthrough st {state 0 x (acc+n*x) with values := [.i64 (acc+n*x)]} := by
    change exec _ _ _ _ [whileLT guardCode update, .localGet 2] _ = _
    rw [exec, body]
    simp [exec, execOne.eq_def, Locals.get, state]
  rw [run_def (f := fn) (by rfl) (by rfl)]
  change finish _ _ _ fn _ (exec _ _ _ (state n x acc) fn.body _) = _
  rw [result]
  rfl

#print axioms native_path
#print axioms tick
#print axioms iterations_of_tick
#print axioms iterations
#print axioms run

end LeanExe.X86.MulLoop
