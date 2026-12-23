module

public import DirectX86.SseTest
public import DirectX86.FloatBits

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

theorem Calculates.floatTest (test : Test)
    (result : (if test.answer wide (Bits.zext (width wide) left.toBitVec) (Bits.zext (width wide) w.toBitVec)
        then 1#64 else 0#64) = word.toBitVec) :
    Calculates c (FP.comparison wide test.byte).emit left (some w) (some word) := by
  rintro a b st ws y seen ⟨here,lhs,rhs⟩
  obtain ⟨code,stop⟩ := Seen.raw seen
  rw [stop]
  refine (here.compareFloat test (wide := wide) code).mono ?_
  rintro z ⟨r,answer⟩
  exact ⟨r,by rw [answer,lhs,rhs _ rfl,result]⟩

theorem arithmeticValue (wide : Bool) (k : Calculation) :
    Agrees (arithmetic wide k.op)
      (fun x y => (arithmetic wide k.op Mxcsr.initial x y).value) := by
  intro f std x y
  rw [normalized std]
  cases wide <;> cases k <;> rfl

theorem Calculates.floatBinary (k : Calculation)
    (result : canonical wide
      (arithmetic wide k.op Mxcsr.initial (Bits.zext (width wide) left.toBitVec)
        (Bits.zext (width wide) w.toBitVec)).value = word.toBitVec) :
    Calculates c (FP.arithmetic wide k.byte).emit left (some w) (some word) := by
  rintro a b st ws y seen ⟨here,lhs,rhs⟩
  have h : Seen c.view (Native.raw (FP.input wide ++ FP.second wide ++ k.bytes wide ++ FP.canonical wide))
      a () b := seen
  obtain ⟨code,stop⟩ := h.raw
  obtain ⟨start,finish⟩ := code.split
  rw [stop,List.length_append,← Nat.add_assoc]
  refine (here.binaryOp start (k.encoded _) (binary _ _ _) (arithmeticValue _ _)).thenDo ?_
  rintro mid ⟨r,xmm⟩
  refine (r.canonical finish).mono ?_
  rintro z ⟨after,u⟩
  exact ⟨after,by rw [u,xmm,lhs,rhs _ rfl]; exact result⟩

theorem Calculates.floatUnary {action : ScalarOp wide}
    (enc : SSE.Encoded bytes instr) (act : Lane wide instr 0 action)
    (std : ∀ f : SIMD, f.standard → ∀ x, (action f.mxcsr x x).value =
      (action Mxcsr.initial x x).value)
    (result : let x := Bits.zext (width wide) left.toBitVec
              canonical wide (action Mxcsr.initial x x).value = word.toBitVec) :
    Calculates c (Native.raw (FP.input wide ++ bytes ++ FP.canonical wide)) left none (some word) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  obtain ⟨code,stop⟩ := seen.raw
  obtain ⟨start,finish⟩ := code.split
  rw [stop,List.length_append,← Nat.add_assoc]
  refine (here.unaryOp start enc act (answer := fun x => (action Mxcsr.initial x x).value) std).thenDo ?_
  rintro mid ⟨r,xmm⟩
  refine (r.canonical finish).mono ?_
  rintro z ⟨after,u⟩
  exact ⟨after,by rw [u,xmm,lhs]; exact result⟩

theorem Calculates.floatSqrt
    (result : let x := Bits.zext (width wide) left.toBitVec
              canonical wide (radical wide Mxcsr.initial x x).value = word.toBitVec) :
    Calculates c (FP.sqrt wide).emit left none (some word) := by
  refine Calculates.floatUnary (sqrtOp wide) (SSE.sqrt wide) ?_ result
  intro f std x
  rw [normalized std]
  cases wide <;> rfl

theorem Calculates.floatNearest
    (result : let x := Bits.zext 32 left.toBitVec
              canonical false (nearestOp Mxcsr.initial x x).value = word.toBitVec) :
    Calculates c (Native.raw (FP.input false ++ [0x66,0x0f,0x3a,0x0a,0xc0,8] ++ FP.canonical false))
      left none (some word) := by
  refine Calculates.floatUnary nearestSS nearest ?_ result
  intro f std x
  rw [normalized std]
  rfl

#print axioms Calculates.floatBinary
#print axioms Calculates.floatSqrt
#print axioms Calculates.floatNearest
#print axioms Calculates.floatTest

end LeanExe.X86.Execution.Sim
