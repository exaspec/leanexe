module

public import DirectX86.TypedNarrow

/-! Narrow comparisons use the same CMP instruction as i64. The operand
invariant is needed to justify this even for an equality or zero test. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

inductive Compare32 where
  | eq | lt | gt | le | ge

namespace Compare32

def op : Compare32 → Instruction
  | .eq => .eq
  | .lt => .ltU
  | .gt => .gtU
  | .le => .leU
  | .ge => .geU

def cond : Compare32 → Cond
  | .eq => .equal
  | .lt => .below
  | .gt => .above
  | .le => .belowOrEqual
  | .ge => .aboveOrEqual

def test (r : Compare32) (a b : UInt64) : UInt32 :=
  match r with
  | .eq => Relation.eq.test a b
  | .lt => Relation.ult.test a b
  | .gt => if a > b then 1 else 0
  | .le => Relation.ule.test a b
  | .ge => Relation.uge.test a b

theorem correct (r : Compare32) (a b : UInt64) (f : Flags) :
    extendAL (Bits.splice a.toBitVec 0 (Bits.ofBool 8
      (r.cond.holds (compareFlags a.toBitVec b.toBitVec f)))) =
      (r.test a b).toUInt64.toBitVec := by
  cases r with
  | eq => exact Relation.correct .eq a b f
  | lt => exact Relation.correct .ult a b f
  | le => exact Relation.correct .ule a b f
  | ge => exact Relation.correct .uge a b f
  | gt =>
    have cmp := Relation.holds .ule a b f
    change Cond.belowOrEqual.holds _ = true ↔ _ at cmp
    simp [Relation.test] at cmp
    rw [Loop.extract]
    change Bits.ofBool 64
      (!Cond.belowOrEqual.holds (compareFlags a.toBitVec b.toBitVec f)) = _
    by_cases h : a ≤ b
    · rw [cmp.mpr h, test, ite_eq_right (show ¬a > b by simpa [gt_iff_lt] using h)]
      rfl
    · rw [Bool.eq_false_iff.mpr (mt cmp.mp h), test, ite_eq_left (show a > b by simpa [gt_iff_lt] using h)]
      rfl

theorem eval (r : Compare32) {α : Type} (x y : UInt32) (fuel : Nat) (m : Module)
    (st : Store α) (host : HostEnv α) (args rest : List Value) :
    execOne (fuel+1) m st ⟨args, [], .i32 y :: .i32 x :: rest⟩ r.op host =
      .Fallthrough st ⟨args, [], .i32 (r.test x.toUInt64 y.toUInt64) :: rest⟩ := by
  cases r <;> rw [execOne.eq_def] <;> simp [op, test, Relation.test]
  have h : x.toUInt64 = y.toUInt64 ↔ x = y := by
    rw [← UInt64.toNat_inj, ← UInt32.toNat_inj]
    simp
  simp [h]

end Compare32

variable {n off : Nat} {text : List Byte} {ps ts : List ValueType}

theorem Span.compare32 (r : Compare32) (room : ps.length+ts.length+1 < n)
    (ok : compareCode text off (ps.length+ts.length) r.cond = true) :
    Span text ps n off (off+33) (.i32 :: .i32 :: ts) (.i32 :: ts) [r.op] ts.length 0 := by
  refine pair32 (fun a b => r.test a.toUInt64 b.toUInt64) r.eval ?_
  intro ws i left right
  rw [left, right]
  intro X base sp a v atA
  exact .more (compareCode_run r.cond r.test r.correct atA room ok) fun _ _ post => .done post

theorem Span.zero32 (room : ps.length+ts.length < n)
    (ok : Condition.zero.check text off (ps.length+ts.length) = true) :
    Span text ps n off (off+25) (.i32 :: ts) (.i32 :: ts) [.eqz] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    let i := ps.length+ts.length
    refine ⟨_, _, tail.push (.i32 (Condition.zero.test (ws i) (ws (i+1)))), Holds.change tail.length.ge, ?_, ?_⟩
    · intro α fuel m st host
      rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
      have clean : (low32 (ws i)).toUInt64 = ws i := top.clean
      have eq : low32 (ws i) = 0 ↔ ws i = 0 := by
        rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, ← clean]
        simp [low32]
      simp [decode, Condition.test, eq, i]
    · intro X base sp a v atA
      exact .more (Condition.run (pred := .zero) atA room ok) fun _ _ post => .done post

#print axioms Span.compare32
#print axioms Span.zero32

end LeanExe.X86.Native.Typed
