module

public import DirectX86.SseCut
public import DirectX86.FloatUnsigned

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

theorem resultJump {k : Label} (here : InFrame c.alloc st ws a.code.size y)
    (jump : Seen c.view (Native.jump k) a () b) (mark : LabelAt c.view k p)
    (answer : y.a.gpr.get .rax = word.toBitVec) :
    Quiet X y (Computed c st ws p (some word)) := by
  refine (here.jump jump rfl mark).mono ?_
  rintro z ⟨r,eq,_⟩
  exact ⟨r,by rw [eq,answer]⟩

theorem Calculates.toUnsigned (wide : Bool) (x : UInt64) :
    Calculates c (FP.toUnsigned wide).emit x none
      (some (unsignedSource (point wide x))) := by
  rintro a b st ws y seen ⟨here,rax,_⟩
  simp only [FP.toUnsigned] at seen
  obtain ⟨_,_,one,more⟩ := seen.split fresh_t (by preserve)
  obtain ⟨_,_,two,more⟩ := more.split fresh_t (by preserve)
  obtain ⟨_,_,three,more⟩ := more.split fresh_t (by preserve)
  obtain ⟨_,_,four,more⟩ := more.split fresh_t (by preserve)
  obtain ⟨_,_,test,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpZ,more⟩ := more.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,maxTest,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpM,more⟩ := more.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,midTest,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpL,more⟩ := more.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,sub,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,set,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpH,more⟩ := more.split (jump_t _) (by preserve)
  obtain ⟨_,_,lowM,more⟩ := more.split (mark_t _) (by preserve)
  obtain ⟨_,_,cvt,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpS,more⟩ := more.split (jump_t _) (by preserve)
  obtain ⟨_,_,maxM,more⟩ := more.split (mark_t _) (by preserve)
  obtain ⟨_,_,max,more⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨_,_,jumpMax,more⟩ := more.split (jump_t _) (by preserve)
  obtain ⟨_,_,zeroM,more⟩ := more.split (mark_t _) (by preserve)
  obtain ⟨_,_,zero,more⟩ := more.split (raw_t _) (by preserve)
  rw [more.mark.2]
  rw [← one.fresh.2,← two.fresh.2,← three.fresh.2,← four.fresh.2] at here
  refine (here.compareZero (wide := wide) test.raw.1).thenDo ?_
  rintro u ⟨atZero,operand,cond⟩
  rw [rax] at operand cond
  erw [← test.raw.2] at atZero
  apply Quiet.after (atZero.jcc .belowOrEqual jumpZ rfl zeroM.mark.1)
  rintro r v ⟨z,_,_⟩
  by_cases clear : Cond.belowOrEqual.holds u.a.flags = true
  · rw [ite_eq_left clear,← zeroM.mark.2] at z
    rw [nonpositive (x := point wide x) (cond.mp clear),zero.raw.2]
    refine (z.toZero zero.raw.1).mono ?_
    rintro w ⟨r,eq⟩
    exact ⟨r,eq⟩
  rw [ite_eq_right clear] at z
  have hn : nan (point wide x) = false :=
    Bool.eq_false_iff.mpr fun h => clear (cond.mpr (.inl h))
  have pos : 0 < scaled (point wide x) :=
    Int.lt_of_not_ge fun h => clear (cond.mpr (.inr h))
  refine (z.limitTest (limit64 wide) maxTest rfl (operand := point wide x) operand).thenDo ?_
  rintro t ⟨atMax,op,_,mx⟩
  apply Quiet.after (atMax.jcc .aboveOrEqual jumpM rfl maxM.mark.1)
  rintro r v ⟨big,_,_⟩
  by_cases large : Cond.aboveOrEqual.holds t.a.flags = true
  · rw [ite_eq_left large,← maxM.mark.2] at big
    rw [unsigned_max hn (mx.mp large).2]
    refine (big.toMax max.raw.1).thenDo ?_
    rintro u ⟨r,eq⟩
    erw [← max.raw.2] at r
    exact resultJump r jumpMax more.mark.1 eq
  rw [ite_eq_right large] at big
  have lt : scaled (point wide x) < (threshold wide 64 : Int) :=
    Int.lt_of_not_ge fun h => large (mx.mpr ⟨hn,h⟩)
  obtain ⟨hx,hv,result⟩ := unsigned_range hn pos lt
  rw [result]
  refine (big.limitTest (limit63 wide) midTest rfl op).thenDo ?_
  rintro t ⟨atMid,op,offset,mid⟩
  apply Quiet.after (atMid.jcc .below jumpL rfl lowM.mark.1)
  rintro r v ⟨part,_,_⟩
  have below : Cond.below.holds t.a.flags = true ↔ magnitude (point wide x) < threshold wide 63 := by
    have h : Cond.below.holds t.a.flags = true ↔ ¬Cond.aboveOrEqual.holds t.a.flags = true := by
      simp [Cond.holds]
    rw [h,mid,hv,hn]
    simp
  by_cases small : Cond.below.holds t.a.flags = true
  · rw [ite_eq_left small,← lowM.mark.2] at part
    refine (part.lowResult cvt rfl op hx (below.mp small)).thenDo ?_
    rintro u ⟨r,eq⟩
    exact resultJump r jumpS more.mark.1 eq
  · rw [ite_eq_right small] at part
    have lo := Nat.le_of_not_lt (mt below.mpr small)
    refine (part.highResult sub set rfl op offset hx lo (by omega)).thenDo ?_
    rintro u ⟨r,eq⟩
    exact resultJump r jumpH more.mark.1 eq

theorem Handles.i64TruncSatF32U : Handles c .i64TruncSatF32U := by
  refine Handles.unary (FP.toUnsigned false) (fun _ _ => rfl) rfl (to_t _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ok
  refine .ok (val := .i64 (Wasm.i64TruncSatF32U x)) (fun _ _ _ => .scalarFloat1 rfl rfl) (.i64 _) ?_
  have h : unsignedSource (point false x.toUInt64) = Wasm.i64TruncSatF32U x := by
    rw [SSE.point,narrowValue]
    exact SSE.source32 x
  rw [← h]
  exact Calculates.toUnsigned false x.toUInt64

theorem Handles.i64TruncSatF64U : Handles c .i64TruncSatF64U := by
  refine Handles.unary (FP.toUnsigned true) (fun _ _ => rfl) rfl (to_t _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f64 ok
  refine .ok (val := .i64 (Wasm.i64TruncSatF64U x)) (fun _ _ _ => .scalarFloat1 rfl rfl) (.i64 _) ?_
  have h : unsignedSource (point true x) = Wasm.i64TruncSatF64U x := by
    rw [SSE.point,wideValue]
    exact SSE.source64 x
  rw [← h]
  exact Calculates.toUnsigned true x

#print axioms Handles.i64TruncSatF32U
#print axioms Handles.i64TruncSatF64U

end LeanExe.X86.Execution.Sim
