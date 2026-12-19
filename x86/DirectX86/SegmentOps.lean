module

public import DirectX86.Segment

/-! Three constructors for straight-line simulation. Each identifies
the compiler's exact byte extension and the same word on both stacks. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Native

variable {c : Context} {a : Point} {i dst : Nat}

def Point.push (a : Point) (dst : Nat) (val : UInt64) : Point :=
  ⟨.i64 :: a.types, .i64 val :: a.values, put a.words dst val⟩

theorem Segment.localGet (ty : c.f.locals[i]? = some .i64)
    (value : (a.source c).get i = some (.i64 (a.words i)))
    (atDst : c.f.locals.length + a.types.length = dst)
    (room : dst < c.n) (fits : 8*(dst+1) < 2^31)
    (enc : checkFill ((pushLocal i dst).map UInt8.toBitVec) 0 dst (.localWord i) = true) :
    Segment c a (a.push dst (a.words i)) [.localGet i] (pushLocal i dst) (dst+1) 2 := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ty
  refine ⟨by simp [straight], ?_, ?_, ?_⟩
  · intro builder rest
    exact plain_cons rest (emit_local c.m c.f c.base _ builder ty atDst fits)
  · intro α fuel st env rest
    simp only [List.singleton_append, Wasm.exec, Wasm.execOne.eq_def, value]
    rfl
  · exact Interval.fill (arg := .localWord i) (show i < c.n by omega) room enc
      (by simp [pushLocal, Native.word, Native.le, Input.width])

theorem Segment.literal (x : UInt64) (atDst : c.f.locals.length + a.types.length = dst)
    (room : dst < c.n) (fits : 8*(dst+1) < 2^31)
    (enc : checkFill ((pushLiteral x dst).map UInt8.toBitVec) 0 dst (.literal x) = true) :
    Segment c a (a.push dst x) [.constI64 x] (pushLiteral x dst) (dst+1) 2 := by
  refine ⟨by simp [straight], ?_, ?_, ?_⟩
  · intro builder rest
    exact plain_cons rest (emit_literal c.m c.f c.base _ builder x atDst fits)
  · intro α fuel st env rest
    simp only [List.singleton_append, Wasm.exec, Wasm.execOne.eq_def]
    rfl
  · exact Interval.fill (arg := .literal x) trivial room enc
      (by simp [pushLiteral, Native.word, Native.le, Input.width])

def operands (a : Point) (i : Nat) : Point :=
  ⟨.i64 :: .i64 :: a.types, .i64 (a.words (i+1)) :: .i64 (a.words i) :: a.values, a.words⟩

theorem Segment.binary (op : BinOp) (a : Point) (base : c.base ≤ a.types.length)
    (atDst : c.f.locals.length + a.types.length = dst)
    (room : dst+1 < c.n) (enc : verified op dst = true) :
    Segment c (operands a dst) (a.push dst (result op (a.words dst) (a.words (dst+1))))
      [source op] (block op dst) (dst+2) 4 := by
  have impl := implements enc
  refine ⟨?_, ?_, ?_, Interval.binary impl room⟩
  · cases op <;> simp [straight, source]
  · intro builder rest
    exact plain_cons rest (impl.1 c.m c.f c.base _ builder base atDst)
  · intro α fuel st env rest
    simp only [List.singleton_append, operands, Point.source, Point.push, Wasm.exec, source_step]

#print axioms Segment.localGet
#print axioms Segment.literal
#print axioms Segment.binary

end LeanExe.X86.Slot
