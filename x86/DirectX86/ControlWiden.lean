module

public import DirectX86.ControlChunk
public import DirectX86.Wrap

/-! Check a narrowed result and its zero-extension back into a word.
The source conversion and the actual slot loads and stores are separate
obligations, including the high half of each result. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {text : List Byte} {k n off h : Nat}

theorem word32 (x : UInt32) : UInt64.ofNat x.toNat = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp

def lift32 (op : Instruction) (height mid : Nat) (val : Words → UInt32)
    (flat : Flat.One op) (room : k+h < n)
    (source : ∀ {α : Type} (ws : Words) (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α),
      execOne (fuel+1) m st (frame k height ws) op host =
        .Fallthrough st ⟨arguments k ws, [], .i32 (val ws) :: Linear.values k ws h⟩)
    (native : ∀ {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView} {ws : Words},
      At X base text sp n ws off a v →
        Path X (Arrived X base text sp n (put ws (k+h) (val ws).toUInt64) mid a v) a v)
    (next : checkFill text mid (k+h) (.localWord (k+h)) = true) :
    Chunk text k n off height [op, .extendUI32] :=
  ⟨mid+16, h+1, Flat.cons flat (Flat.cons Flat.extendUI32 Flat.empty), by
    intro ws
    refine ⟨put ws (k+h) (val ws).toUInt64, ?_, ?_⟩
    · intro α fuel m st host q
      rw [List.cons_append, exec, source]
      simp only [List.cons_append, List.nil_append, exec, execOne.eq_def, frame,
        Linear.arguments_keep (Nat.le_add_right k h), Linear.values,
        Linear.values_put (Or.inr (Nat.le_refl (k+h))), word32]
      simp only [put, ↓reduceIte]
    · intro X base sp a v init
      refine (native init).bind ?_
      rintro b w ⟨pc, kept, writes⟩
      refine (extendSlot pc room next).bind ?_
      rintro c u ⟨here, ok, memory⟩
      exact .done ⟨here, kept.trans ok, writes.trans memory⟩⟩

def literal32 (x : UInt32) (room : k+h < n)
    (valid : checkFill text off (k+h) (.literal x.toUInt64) = true)
    (next : checkFill text (off+18) (k+h) (.localWord (k+h)) = true) :
    Chunk text k n off h [.const x, .extendUI32] :=
  lift32 (.const x) h (off+18) (fun _ => x) (by
    intro α fuel m st s host
    cases fuel <;> rw [execOne.eq_def, execOne.eq_def] <;> rfl) room
    (by intro α ws fuel m st host; rw [execOne.eq_def]; rfl)
    (by
      intro X base sp a v ws init
      exact .more (fillFramed (arg := .literal x.toUInt64) init trivial room valid)
        fun _ _ post => .done post) next

def lowWord (room : k+h < n) (valid : checkWrap (k+h) = true)
    (bytes : sliceOK text off (wrapBytes (k+h)) = true)
    (next : checkFill text (off+18) (k+h) (.localWord (k+h)) = true) :
    Chunk text k n off (h+1) [.wrapI64, .extendUI32] :=
  lift32 .wrapI64 (h+1) (off+18) (fun ws => low32 (ws (k+h))) (by
    intro α fuel m st s host
    cases fuel with
    | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
    | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl) room
    (by intro α ws fuel m st host; rw [execOne.eq_def]; rfl)
    (by
      intro X base sp a v ws init
      have step := inside (Interval.wrap ws room valid) bytes init
      rw [show (wrapBytes (k+h)).length = 18 by simp [wrapBytes, word, le]] at step
      exact step) next

#print axioms literal32
#print axioms lowWord

def widened (text : List Byte) (k n off height : Nat) (op : Instruction) :
    Option (Chunk text k n off height [op, .extendUI32]) :=
  match op with
  | .const x => do
    let i := k+height
    if ok : i < n ∧ checkFill text off i (.literal x.toUInt64) ∧
        checkFill text (off+18) i (.localWord i) then
      return literal32 x ok.1 ok.2.1 ok.2.2
    else none
  | .wrapI64 => do
    let h := height-1
    let i := k+h
    if ok : height = h+1 ∧ i < n ∧ checkWrap i ∧ sliceOK text off (wrapBytes i) ∧
        checkFill text (off+18) i (.localWord i) then
      return ok.1.symm ▸ lowWord ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
    else none
  | other => do
    let ⟨pred, found⟩ ← Condition.read other
    let h := height - pred.height
    let i := k+h
    if ok : height = h+pred.height ∧ i+pred.lastSlot < n ∧ pred.check text off i ∧
        checkFill text (off+pred.size) i (.localWord i) then
      let piece := pred.widen text k n off h ok.2.1 ok.2.2.1 ok.2.2.2
      return found.symm ▸ ok.1.symm ▸ piece
    else none

#print axioms widened

end LeanExe.X86.Native.Control
