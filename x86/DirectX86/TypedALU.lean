module

public import DirectX86.TypedOps

/-! Integer binary operations and comparisons under a typed stack prefix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {n off last : Nat} {text : List Byte} {t : ValueType} {op : Instruction}
    {ps ts : List ValueType}

theorem Span.pair64 (value : UInt64 → UInt64 → Value)
    (enc : ∀ x y, Encodes t (bits (value x y)) (value x y))
    (eval : ∀ {α : Type} (x y : UInt64) (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α)
      (args rest : List Value),
      execOne (fuel+1) m st ⟨args, [], .i64 y :: .i64 x :: rest⟩ op host =
        .Fallthrough st ⟨args, [], value x y :: rest⟩)
    (run : ∀ ws, let i := ps.length+ts.length
      Runs text n off last ws (put ws i (bits (value (ws i) (ws (i+1)))))) :
    Span text ps n off last (.i64 :: .i64 :: ts) (t :: ts) [op] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons right more =>
    cases more with
    | cons left tail =>
      let i := ps.length + ts.length
      refine ⟨_, _, tail.push (enc (ws i) (ws (i+1))), Holds.pair tail.length.ge, ?_, run ws⟩
      intro α fuel m st host
      rw [← right.read, ← left.read, state, state, params_keep (Nat.le_add_right _ _)]
      exact eval _ _ _ _ _ _ _ _

theorem Span.binary (s : BinOp) (room : ps.length+ts.length+1 < n)
    (valid : verified s (ps.length+ts.length) = true)
    (bytes : sliceOK text off (Slot.block s (ps.length+ts.length)) = true) :
    Span text ps n off (off+(Slot.block s (ps.length+ts.length)).length)
      (.i64 :: .i64 :: ts) (.i64 :: ts) [source s] ts.length 0 := by
  refine pair64 (fun x y => .i64 (result s x y)) (fun x y => .i64 _) ?_ ?_
  · exact fun x y fuel m st host args rest => source_step s x y fuel m st host args [] rest
  · intro ws i X base sp a v atA
    exact inside (Interval.binary (implements valid) room) bytes atA

theorem Span.shift (s : ShiftKind) (room : ps.length+ts.length+1 < n)
    (ok : s.checked (ps.length+ts.length) = true)
    (bytes : sliceOK text off (pairBytes s.bytes (ps.length+ts.length)) = true) :
    Span text ps n off (off+(pairBytes s.bytes (ps.length+ts.length)).length)
      (.i64 :: .i64 :: ts) (.i64 :: ts) [s.op] ts.length 0 := by
  refine pair64 (fun x y => .i64 (s.eval x y)) (fun x y => .i64 _) ?_ ?_
  · intro α x y fuel m st host args rest
    cases s <;> rw [execOne.eq_def] <;> rfl
  · simp only [ShiftKind.checked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨_, len⟩, left⟩, right⟩, alu⟩, save⟩ := ok
    intro ws i X base sp a v atA
    exact inside (Interval.of_computes (computePair (fn := s.apply) len left right alu save
      s.shift (s.correct _ _)) room) bytes atA

theorem Span.compare (r : Relation) (room : ps.length+ts.length+1 < n)
    (ok : (Condition.binary r).check text off (ps.length+ts.length) = true) :
    Span text ps n off (off+33) (.i64 :: .i64 :: ts) (.i32 :: ts) [r.op] ts.length 0 := by
  refine pair64 (fun x y => .i32 (r.test x y)) (fun x y => .i32 _) ?_ ?_
  · intro α x y fuel m st host args rest
    cases r <;> rw [execOne.eq_def] <;> rfl
  · intro ws i X base sp a v atA
    exact .more (Condition.run (pred := .binary r) atA room ok) fun _ _ post => .done post

theorem Span.zero (room : ps.length+ts.length < n)
    (ok : Condition.zero.check text off (ps.length+ts.length) = true) :
    Span text ps n off (off+25) (.i64 :: ts) (.i32 :: ts) [.eqzI64] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    let i := ps.length+ts.length
    refine ⟨_, _, tail.push (.i32 (Condition.zero.test (ws i) (ws (i+1)))), Holds.change tail.length.ge, ?_, ?_⟩
    · intro α fuel m st host
      rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
      rfl
    · intro X base sp a v atA
      exact .more (Condition.run (pred := .zero) atA room ok) fun _ _ post => .done post

#print axioms Span.binary
#print axioms Span.shift
#print axioms Span.compare
#print axioms Span.zero

end LeanExe.X86.Native.Typed
