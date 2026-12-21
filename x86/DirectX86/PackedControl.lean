module

public import DirectX86.PackedStack

@[expose] public section

namespace LeanExe.X86.Native.Packed
open Wasm

theorem branch_same (f : Frame) (base : Nat) (s : Stack) (t : Target) :
    Same (branch f base s t) (branch f base s t) := by
  unfold branch
  with_reducible (repeat' first | apply consume_same | emit_step | intro)

theorem exit_same (f : Frame) (base : Nat) (s : Stack) (l : Label) :
    Same (exitIfZero f base s l) (exitIfZero f base s l) := by
  unfold exitIfZero
  with_reducible (repeat' first | apply consume_same | emit_step | intro)

theorem end_same (es : Stack) (s : Option Stack) : Same (checkEnd es s) (checkEnd es s) := by
  unfold checkEnd
  same_emit

theorem block_same (pa ra : Nat) (ps rs : Stack) :
    Same (checkBlock pa ra ps rs) (checkBlock pa ra ps rs) := by
  unfold checkBlock
  same_emit

theorem sequence_same (m : Module) (f : Frame) (d : Nat) (ls : List Target) (s : Stack)
    (p : Program) : Same (sequence m f d ls s p) (sequence m f d ls s p) := by
  induction d generalizing ls s p with
  | zero =>
    rw [sequence.eq_1, sequence.eq_1]
    exact fail _
  | succ d ih =>
    rw [sequence.eq_2, sequence.eq_2]
    with_reducible (repeat' first | emit_step | intro)
    all_goals dsimp only
    all_goals
      with_reducible (repeat' first
        | apply ih | apply branch_same | apply exit_same | apply end_same | apply block_same
        | apply fault_same | apply plain_same | emit_step | (intro) | split)

theorem dry_run {α β : Type} {x : Build α} {y : Emit PackedText α}
    {f : α × Builder → Build β} {g : α × State → Emit PackedText β}
    (first : Same x y) (rest : ∀ a b, Same (f (a, b)) (g (a, pack b))) :
    Same (liftM (x.run {}) >>= f) (liftM (y.run {}) >>= g) := by
  intro b
  rw [show y.run {} = _ from first {}]
  cases x.run {} with
  | error _ => rfl
  | ok r => exact rest r.1 r.2 b

theorem function_same (m : Module) (i : Nat) (fn : Function) (d : Nat) :
    Same (compileFunction m i fn d) (compileFunction m i fn d) := by
  unfold compileFunction
  with_reducible (repeat' first
    | apply enter_same | apply leave_same | apply register_same | apply dry_run
    | apply sequence_same | apply end_same | emit_step | (intro) | split)

theorem generate_same (m : Module) (d : Nat) : Same (generate m d) (generate m d) := by
  unfold generate
  with_reducible (repeat' first | apply stub_same | emit_step | intro)
  rename_i fn z
  dsimp only
  cases Std.Stream.next? z with
  | none => exact ret _
  | some p =>
    rcases p with ⟨_,_⟩
    with_reducible (repeat' first | apply function_same | emit_step | intro)

#print axioms generate_same
#print axioms sequence_same

end LeanExe.X86.Native.Packed
