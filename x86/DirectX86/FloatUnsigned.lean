module

public import DirectX86.SseHalfFrame
public import DirectX86.FloatSigned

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
open SSE _root_.X86.Insn

variable {wide : Bool} {bytes : List UInt8} {instr : Instr}

open Interval.Stays

theorem finishFloat (here : InFrame c.alloc st ws a.code.size y)
    (seen : Seen c.view (Native.raw (FP.outputBits wide)) a () b)
    (eq : SSE.bits (low y.f wide 0) = word.toBitVec) :
    Quiet X y (Computed c st ws b.code.size (some word)) := by
  obtain ⟨code,stop⟩ := seen.raw
  rw [stop]
  refine (here.vectorOp code (outputBits _) (SSE.toInt _)).mono ?_
  rintro z ⟨r,keep,_⟩
  exact ⟨r,by rw [keep,IntRegs.set,Table.get_set_self]; exact eq⟩

theorem Calculates.fromUnsigned (wide : Bool) (x : UInt64)
    (answer : (fromSigned wide x.toNat).zext 64 = word.toBitVec) :
    Calculates c (FP.fromUnsigned wide).emit x none (some word) := by
  rintro a b st ws y seen ⟨here,rax,_⟩
  simp only [FP.fromUnsigned] at seen
  obtain ⟨_,_,small,more⟩ := seen.split fresh_t (by preserve)
  obtain ⟨_,_,done,more⟩ := more.split fresh_t (by preserve)
  obtain ⟨_,_,test,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jcc,more⟩ := more.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,halve,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,large,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,add,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jump,more⟩ := more.split (jump_t _) (by preserve)
  obtain ⟨_,_,enter,more⟩ := more.split (mark_t _) (by preserve)
  obtain ⟨_,_,lower,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,leave,save⟩ := more.split (mark_t _) (by preserve)
  rw [← small.fresh.2,← done.fresh.2] at here
  apply Quiet.after (here.testA test rfl)
  rintro r v ⟨atJump,regs,sf⟩
  apply Quiet.after (atJump.jcc .nonNegative jcc rfl enter.mark.1)
  rintro u m ⟨atPath,regs',_⟩
  have cond : Cond.nonNegative.holds r.flags = true ↔ x.toNat < 2^63 := by
    change (!r.flags.sf) = true ↔ _
    rw [sf,rax]
    erw [bitSign (w := true) x.toBitVec]
    change (!decide (2^63 ≤ x.toNat)) = true ↔ _
    simp
  have aEq : u.gpr.get .rax = x.toBitVec := by rw [regs',regs,rax]
  by_cases h : x.toNat < 2^63
  · rw [ite_eq_left (cond.mpr h),← enter.mark.2] at atPath
    refine (atPath.convert lower.raw.1 (cvt64 wide)).thenDo ?_
    rintro z ⟨r,eq⟩
    rw [← lower.raw.2,← leave.mark.2] at r
    apply finishFloat r save
    change low z.f wide 0 = fromSigned wide ((u.gpr.get .rax).zext (width true)).toInt at eq
    erw [aEq,wideValue,signedNat x.toBitVec h] at eq
    rw [eq]
    exact answer
  · rw [ite_eq_right (mt cond.mp h)] at atPath
    have upper : 2^63 ≤ (u.gpr.get .rax).toNat := by rw [aEq]; exact Nat.le_of_not_lt h
    obtain ⟨c₁,h₁⟩ := halve.raw
    obtain ⟨c₂,h₂⟩ := large.raw
    obtain ⟨c₃,h₃⟩ := add.raw
    rw [h₁] at c₂ h₂
    rw [h₂] at c₃ h₃
    refine (atPath.large (wide := wide) c₁ c₂ c₃ upper).thenDo ?_
    rintro z ⟨r,eq⟩
    erw [← h₃] at r
    refine (r.jump jump rfl leave.mark.1).thenDo ?_
    rintro v ⟨r',_,f⟩
    rw [← leave.mark.2] at r'
    apply finishFloat r' save
    rw [f,eq]
    change (fromSigned wide (u.gpr.get .rax).toNat).zext 64 = _
    rw [aEq]
    exact answer

theorem Handles.f32ConvertI64U : Handles c .f32ConvertI64U := by
  refine Handles.unary (FP.fromUnsigned false) (fun _ _ => rfl) rfl (from_t _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_i64 ok
  exact .ok (val := .f32 (Wasm.f32ConvertI64U x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) (Calculates.fromUnsigned false x (word := (Wasm.f32ConvertI64U x).toUInt64) (unsigned32 x))

theorem Handles.f64ConvertI64U : Handles c .f64ConvertI64U := by
  refine Handles.unary (FP.fromUnsigned true) (fun _ _ => rfl) rfl (from_t _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_i64 ok
  exact .ok (val := .f64 (Wasm.f64ConvertI64U x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f64 _) (Calculates.fromUnsigned true x (word := (Wasm.f64ConvertI64U x)) (unsigned64 x))

#print axioms Handles.f32ConvertI64U
#print axioms Handles.f64ConvertI64U

end LeanExe.X86.Execution.Sim
