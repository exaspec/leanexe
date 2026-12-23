module

public import DirectX86.ControlRegion
public import DirectX86.ControlFrame
public import DirectX86.ControlRecursion

/-! From a validated region and a result expression to execution in a
real frame. The result and termination premise concern only the source.
Native step counts and intermediate machine states are internal. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

def checkBody (k n : Nat) (body : List UInt8) (r : Region) (q : Program) : Bool :=
  let text := Copy.window k body
  match r.check text k n (15*k), Linear.analyze k n 0 q with
  | some mid, some e =>
    e.height == 1 && sliceOK text mid e.code && mid + e.code.length == 15*k + body.length
  | _, _ => false

variable {α : Type} {X : Setting} {start n k fuel : Nat} {base : U64}
  {a : IntRegs} {v : MachineView} {ws : Words} {body : List UInt8}
  {m : Module} {host : HostEnv α} {st : Store α} {r : Region} {q : Program}

def done (X : Setting) (start k n : Nat) (base : U64) (st : Store α)
    (body : List UInt8) (a : IntRegs) (v : MachineView) : Invariant α :=
  fun t u b w => t = st ∧ ∃ us, u = frame k 1 us ∧
    Arrived X (start+38) (Copy.window k body) base n us (15*k+body.length) a v b w

theorem checkBody_ok (valid : checkBody k n body r q = true)
    (entry : At X (start+38) (Copy.window k body) base n ws (15*k) a v) :
    Follows X (exec (fuel+1) m st (frame k 0 ws) (r.program ++ q) host)
      (Finished (done X start k n base st body a v)) a v := by
  unfold checkBody at valid
  dsimp only at valid
  split at valid <;> try contradiction
  rename_i mid e check checked
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨height, slice⟩, pos⟩ := valid
  refine RunsTo.then_run (Region.check_ok check) entry ?_
  intro vs b w first
  rw [← List.append_nil q]
  refine span checked slice first.1 ?_
  intro us c z last
  rw [pos] at last
  rw [height, exec]
  exact fun _ => .done ⟨rfl, us, rfl, first.trans last⟩

structure Checked (fn : Function) (k n : Nat) (body : List UInt8) (r : Region) (q : Program) : Prop where
  params : fn.params = List.replicate k .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  program : fn.body = r.program ++ q
  ok : checkBody k n body r q = true

theorem Checked.execute {i : Nat} {fn : Function} {y : UInt64}
    (ok : Checked fn k n body r q) (lookup : m.funcs[i]? = some fn)
    (source : run (fuel+1) m (m.imports.length+i) st (arguments k ws).reverse host =
      .Success [.i64 y] st) :
    Copy.BodyPath X start k n base ws body y := by
  have input : inputs fn (arguments k ws).reverse = frame k 0 ws := by
    have len : fn.numParams = (arguments k ws).reverse.length := by
      simp [Function.numParams, ok.params, arguments]
    simp only [inputs, len, List.take_length, List.reverse_reverse, Function.toLocals,
      ok.locals, List.map_nil, frame, Linear.values]
  rw [run_def (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup),
    input, ok.program] at source
  have ends : exec (fuel+1) m st (frame k 0 ws) (r.program ++ q) host ≠ .OutOfFuel := by
    intro h
    rw [h] at source
    contradiction
  intro a v entry
  refine (checkBody_ok ok.ok entry ends).bind ?_
  intro b w post
  cases eq : exec (fuel+1) m st (frame k 0 ws) (r.program ++ q) host <;>
    rw [eq] at post source
  case Fallthrough t u =>
    obtain ⟨rfl, us, rfl, endState⟩ := post
    have len : fn.numParams = (arguments k ws).reverse.length := by
      simp [Function.numParams, ok.params, arguments]
    simp only [finish, frame, Linear.values, ok.results, len, List.drop_length,
      List.append_nil, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
      Result.Success.injEq, List.cons.injEq, Value.i64.injEq] at source
    exact .done ⟨us, source.1.1, endState⟩
  all_goals exact False.elim post

#print axioms checkBody_ok
#print axioms Checked.execute

end LeanExe.X86.Native.Control
