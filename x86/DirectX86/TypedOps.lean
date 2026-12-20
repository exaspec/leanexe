module

public import DirectX86.TypedRead

/-! Constants, assignments and slot conversions for mixed scalar frames. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {n i off : Nat} {text : List Byte} {t : ValueType} {x : UInt64} {v : Value}
    {ps ts : List ValueType}

theorem Span.nop : Span text ps n off off ts ts [.nop] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  exact ⟨_, _, fit, Holds.refl, by intro α fuel m st host; rw [execOne.eq_def], Runs.refl⟩

theorem Span.drop : Span text ps n off off (t :: ts) ts [.drop] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons _ tail =>
    exact ⟨_, _, tail, Holds.pop tail.length.ge, by intro α fuel m st host; rw [execOne.eq_def]; rfl, Runs.refl⟩

def literal : Value → Instruction
  | .i32 x => .const x
  | .i64 x => .constI64 x
  | .f32 x => .f32Const x
  | .f64 x => .f64Const x
  | _ => .nop

theorem Span.constant (enc : Encodes t x v) (room : ps.length+ts.length < n)
    (ok : checkFill text off (ps.length+ts.length) (.literal x) = true) :
    Span text ps n off (off+18) ts (t :: ts) [literal v] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  refine ⟨_, _, fit.push enc, Holds.push fit.length.ge Holds.refl, ?_, ?_⟩
  · intro α fuel m st host
    rw [state, state, params_keep (Nat.le_add_right _ _)]
    cases enc <;> rw [execOne.eq_def] <;> rfl
  · intro X base sp a z start
    exact .more (fillFramed (arg := .literal x) start trivial room ok)
      fun _ _ post => .done post

theorem Span.write (tee : Bool) (get : ps[i]? = some t) (room : ps.length+ts.length < n)
    (ok : checkFill text off i (.localWord (ps.length+ts.length)) = true) :
    Span text ps n off (off+16) (t :: ts) (if tee then t :: ts else ts)
      [if tee then .localTee i else .localSet i] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  cases fit with
  | @cons _ _ v vs top tail =>
    refine ⟨put ws i (ws (ps.length+ts.length)), if tee then v :: vs else vs, ?_, ?_, ?_, ?_⟩
    · cases tee with
      | false => exact tail.keep (.inl lt)
      | true => exact (Fits.cons top tail).keep (.inl lt)
    · cases tee
      · exact Holds.pop tail.length.ge
      · exact Holds.refl
    · intro α fuel m st host
      cases tee <;> simp only [Bool.false_eq_true, ↓reduceIte, execOne.eq_def, state,
        Locals.set?, params_length, ite_eq_left lt, params_set get top]
    · intro X base sp a z start
      exact .more (fillFramed (arg := .localWord (ps.length+ts.length)) start room
        (show i < n by omega) ok) fun _ _ post => .done post

theorem Span.wrap (room : ps.length+ts.length < n)
    (ok : castOK text off (ps.length+ts.length) (ps.length+ts.length) = true) :
    Span text ps n off (off+18) (.i64 :: ts) (.i32 :: ts) [.wrapI64] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨_, _, tail.push (.i32 (low32 (ws (ps.length+ts.length)))), Holds.change tail.length.ge, ?_,
      Runs.cast room room ok⟩
    intro α fuel m st host
    rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
    rfl

theorem Span.extend (room : ps.length+ts.length < n)
    (ok : checkFill text off (ps.length+ts.length) (.localWord (ps.length+ts.length)) = true) :
    Span text ps n off (off+16) (.i32 :: ts) (.i64 :: ts) [.extendUI32] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨ws, _, .cons (.i64 _) tail, Holds.change tail.length.ge, ?_, fun start => extendSlot start room ok⟩
    intro α fuel m st host
    have eq := top.word
    rw [← top.read] at eq ⊢
    simp only [bits, decode] at eq
    simp only [state, execOne.eq_def, decode, Control.word32, eq]

#print axioms Span.constant
#print axioms Span.write
#print axioms Span.wrap
#print axioms Span.extend

end LeanExe.X86.Native.Typed
