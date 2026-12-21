module

public import DirectX86.Materialize
public import DirectX86.ScalarMachine

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {action : Build Unit} {scalarOp : Scalar} {src dst : ValueType}
    {left word : UInt64} {right output : Option UInt64} {w : UInt64} {first last : Builder}

open _root_.X86.Insn _root_.X86.Encode _root_.X86.Decode

theorem Calculates.compare (pred : Cond) (a b : UInt64) (v : UInt32)
    (correct : ∀ f : Flags,
      Loop.extendAL (Bits.splice a.toBitVec 0 (Bits.ofBool 8
        (pred.holds (compareFlags a.toBitVec b.toBitVec f)))) = v.toUInt64.toBitVec) :
    Calculates c (raw ([0x48,0x39,0xc8] ++ Native.setcc (condCode pred).toUInt8))
      a (some b) (some v.toUInt64) := by
  rintro start stop st ws y seen ⟨here,rax,rcx⟩
  obtain ⟨slice,after⟩ := seen.raw
  have enc := slice.first.matches (op := Loop.cmp) (by decide +kernel)
  have cells := here.1.cells
  have run : Reaches X (fun r w => Computed c st ws stop.code.size (some v.toUInt64) ⟨r,w,y.f⟩)
      3 y.a y.v := by
    refine Slot.step cells.text cells.low enc here.2 fun _ _ _ _ _ => Loop.compare ?_
    let cmp := {y.a with
      rip := pc c.site.code (start.code.size+3)
      flags := compareFlags (y.a.gpr.get .rax) (y.a.gpr.get .rcx) y.a.flags}
    have next := here.next (b := cmp) (q := start.code.size+3) .refl rfl rfl
    refine (next.materialize pred slice.rest).mono ?_
    rintro d w ⟨done,reg⟩
    rw [after]
    refine ⟨done,?_⟩
    change _ = Bits.ofBool 64 (pred.holds (compareFlags (y.a.gpr.get .rax)
      (y.a.gpr.get .rcx) y.a.flags)) at reg
    rw [reg,rax,rcx _ rfl]
    simpa only [Loop.extract] using correct y.a.flags
  apply Quiet.reaches run
  exact fun _ _ hit => hit

def zeroValue (a : UInt64) : UInt32 := if a = 0 then 1 else 0

theorem Calculates.eqz (a : UInt64) :
    Calculates c (raw ([0x48,0x85,0xc0] ++ Native.setcc 4)) a none
      (some (zeroValue a).toUInt64) := by
  rintro start stop st ws y seen ⟨here,rax,_⟩
  obtain ⟨slice,after⟩ := seen.raw
  have enc := slice.first.matches (op := User.testSelf .rax) (by decide +kernel)
  have cells := here.1.cells
  have run : Reaches X (fun r w =>
      Computed c st ws stop.code.size (some (zeroValue a).toUInt64) ⟨r,w,y.f⟩) 3 y.a y.v := by
    refine Slot.step cells.text cells.low enc here.2 fun _ _ _ _ _ => testDF fun f zf df => ?_
    let tst := {y.a with rip := pc c.site.code (start.code.size+3), flags := f}
    have next := here.next (b := tst) (q := start.code.size+3) .refl df rfl
    refine (next.materialize .equal slice.rest).mono ?_
    rintro d w ⟨done,reg⟩
    rw [after]
    refine ⟨done,?_⟩
    change _ = Bits.ofBool 64 f.zf at reg
    rw [reg,zf,rax]
    by_cases h : a = 0
    · subst a
      rfl
    · have ne : a.toBitVec ≠ 0#64 := mt UInt64.toBitVec_inj.mp h
      rw [zeroValue,ite_eq_right h,Bool.eq_false_iff.mpr (mt beq_iff_eq.mp ne)]
      rfl
  apply Quiet.reaches run
  exact fun _ _ hit => hit

#print axioms Calculates.compare
#print axioms Calculates.eqz

end LeanExe.X86.Execution.Sim
