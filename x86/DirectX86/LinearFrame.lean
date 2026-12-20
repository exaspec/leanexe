module

public import DirectX86.LinearProgram
public import DirectX86.Origin

/-! Recover the input frame of the real function compiler. A linear
program depends on its local types, independently of the labels and
patch offsets chosen for the enclosing function. -/

@[expose] public section

namespace LeanExe.X86.Native

theorem enter_types {fn : Wasm.Function} {b d : Builder} {f : Frame}
    (run : (enter fn).run b = .ok (f, d)) :
    f.locals = fn.params ++ fn.locals ∧ f.results = fn.results := by
  simp only [enter] at run
  split at run
  · contradiction
  repeat' first | obtain ⟨_, _, _, run⟩ := build_bind run | split at run
  all_goals
    rw [StateT.run_pure] at run
    cases run
    exact ⟨rfl, rfl⟩

#print axioms enter_types

end LeanExe.X86.Native

namespace LeanExe.X86.Slot.Linear
open LeanExe.X86.Native

variable {m : Wasm.Module} {f g : Frame} {k n h : Nat} {p : Wasm.Program} {a : Effect}

theorem Op.frame (m : Wasm.Module) (op : Op) (types : f.locals = g.locals) (s : Stack) :
    plain m f 0 s op.instr = plain m g 0 s op.instr := by
  cases f
  cases g
  simp only at types
  subst_vars
  cases op with
  | nop | drop | read | lit => rfl
  | write tee _ => cases tee <;> rfl
  | bin b => cases b <;> rfl
  | shift s => cases s <;> rfl

theorem change_frame (m : Wasm.Module) (ok : analyze k n h p = some a)
    (types : f.locals = g.locals) (s : Stack) :
    plainList m f 0 s p = plainList m g 0 s p := by
  induction p generalizing s h a with
  | nil => rfl
  | cons i p ih =>
    rw [analyze] at ok
    obtain ⟨op, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, recursed, _⟩ := Option.bind_eq_some_iff.mp ok
    rw [← parsed found, plainList, plainList, op.frame m types]
    exact congrArg (fun k => plain m g 0 s op.instr >>= k) (funext (ih recursed))

#print axioms Op.frame
#print axioms change_frame


theorem emitted (m : Wasm.Module) {fn : Wasm.Function} (ok : validate fn n = some a)
    (types : f.locals = fn.params ++ fn.locals)
    (d : Nat) (targets : List Target) (b : Builder) :
    (sequence m f (d+1) targets [] fn.body).run b =
      .ok (some [.i64], extend b a.code a.peak) := by
  have flow := validate_ok m ok
  obtain ⟨_, _, body⟩ := flow.proof (fun _ => 0)
  let g := (callee m fn.params.length n (fun _ => 0)).f
  have agree : f.locals = g.locals := by
    rw [types, flow.locals, List.append_nil]
    exact flow.params
  have run : (sequence m g (d+1) targets [] fn.body).run b =
      .ok (some [.i64], extend b a.code a.peak) := body.lower rfl d targets b
  unfold validate at ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.mp ok
  rw [sequence_plain _ _ _ _ _ _ body.simple, List.length_nil, change_frame m found agree]
  rw [sequence_plain _ _ _ _ _ _ body.simple] at run
  exact run

#print axioms emitted

end LeanExe.X86.Slot.Linear
