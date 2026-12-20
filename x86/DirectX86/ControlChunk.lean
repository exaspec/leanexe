module

public import DirectX86.ControlFlat

/-! A computation can temporarily change the operand types between
two word-stack boundaries. Its proof checks the actual instructions at
the current offset and leaves the prefix of older operands intact. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Chunk (text : List Byte) (k n off h : Nat) (p : Program) where
  last : Nat
  height : Nat
  packed : Flat.Uniform p
  run : ∀ ws, ∃ us,
    (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α) (q : Program),
      exec (fuel+1) m st (frame k h ws) (p ++ q) host =
        exec (fuel+1) m st (frame k height us) q host) ∧
    ∀ {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView},
      At X base text sp n ws off a v → Path X (Arrived X base text sp n us last a v) a v

namespace Flat

theorem predicate (c : Condition) : One c.op := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    cases c with
    | zero => simp only [Condition.op, execOne.eq_def, values]; split <;> rfl
    | binary r =>
      cases r <;> simp only [Condition.op, Relation.op, execOne.eq_def, values] <;>
        split <;> rfl

theorem extendUI32 : One .extendUI32 := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, values]; split <;> rfl

end Flat

theorem Condition.stack (pred : Condition) (k h : Nat) (ws : Words)
    {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α) (q : Program) :
    exec (fuel+1) m st (frame k (h+pred.height) ws) (pred.op :: .extendUI32 :: q) host =
      exec (fuel+1) m st (frame k (h+1) (pred.changed ws (k+h))) q host := by
  simp only [frame, changed, Linear.arguments_keep (Nat.le_add_right k h),
    Linear.values, Linear.values_put (Or.inr (Nat.le_refl (k+h)))]
  simp only [put, ↓reduceIte]
  cases pred with
  | zero => simp only [height, op, test, Linear.values, exec, execOne.eq_def]; split <;> rfl
  | binary r => cases r <;> simp only [height, op, Relation.op, test, Relation.test,
      Linear.values, exec, execOne.eq_def, Nat.add_assoc] <;> split <;> rfl

theorem extendSlot {X : Setting} {base n i off : Nat} {sp : U64} {a : IntRegs}
    {v : MachineView} {ws : Words} {text : List Byte}
    (atA : At X base text sp n ws off a v) (room : i < n)
    (ok : checkFill text off i (.localWord i) = true) :
    Path X (Arrived X base text sp n ws (off+16) a v) a v := by
  have same : put ws i (Input.value ws (.localWord i)) = ws := by
    funext j
    by_cases h : j = i <;> simp [put, h, Input.value]
  refine .more (fillFramed (arg := .localWord i) atA room room ok) ?_
  rintro b w ⟨pc, keeps, outside⟩
  rw [same] at pc
  exact .done ⟨pc, keeps, outside⟩

def Condition.widen (pred : Condition) (text : List Byte) (k n off h : Nat)
    (room : k+h+pred.lastSlot < n) (test : pred.check text off (k+h) = true)
    (next : checkFill text (off+pred.size) (k+h) (.localWord (k+h)) = true) :
    Chunk text k n off (h+pred.height) [pred.op, .extendUI32] :=
  ⟨off+pred.size+16, h+1,
    Flat.cons (Flat.predicate pred) (Flat.cons Flat.extendUI32 Flat.empty), by
    intro ws
    refine ⟨pred.changed ws (k+h), fun fuel m st host q => pred.stack k h ws fuel m st host q, ?_⟩
    intro X base sp a v atA
    have run := Condition.run atA room test
    have work : Path X (Arrived X base text sp n (pred.changed ws (k+h))
        (off+pred.size) a v) a v := by
      cases pred <;> exact .more run fun _ _ r => .done r
    refine work.bind ?_
    rintro b w ⟨pc, kept, writes⟩
    refine (extendSlot pc (by omega) next).bind ?_
    rintro c u ⟨here, ok, memory⟩
    exact .done ⟨here, kept.trans ok, writes.trans memory⟩⟩

#print axioms Condition.stack
#print axioms Condition.widen

end LeanExe.X86.Native.Control
