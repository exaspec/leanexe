module

public import DirectX86.ScalarRule
public import DirectX86.TypedNarrow
public import DirectX86.WordDF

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

theorem Calculates.pair {instr : Instr} {bytes : List UInt8} {eval : Table Gpr U64 → U64}
    (enc : bytes.map UInt8.toBitVec ∈ Bytes.portable instr)
    (effect : SetsKeepingDF instr .rax eval)
    (result : ∀ g : Table Gpr U64, g.get .rax = left.toBitVec → g.get .rcx = w.toBitVec →
        eval g = word.toBitVec) :
    Calculates c (raw bytes) left (some w) (some word) :=
  Calculates.instr enc effect fun g a b => result g a (b _ rfl)

theorem Calculates.binOp (s : BinOp) (a b : UInt64) :
    Calculates c (raw (binaryBytes s)) a (some b) (some (Slot.result s a b)) := by
  refine pair ?_ (binaryDF s) ?_
  · cases s <;> decide +kernel
  · intro g ha hb
    rw [ha,hb]
    rfl

theorem Calculates.shift (s : ShiftKind) (a b : UInt64) :
    Calculates c (raw s.bytes) a (some b) (some (s.eval a b)) := by
  refine pair ?_ s.shiftDF ?_
  · cases s <;> decide +kernel
  · intro g ha hb
    rw [ha,hb]
    exact s.correct a b

theorem low_of_i32 (a : UInt32) : low32 a.toUInt64 = a := by
  simp [low32]

theorem Calculates.narrow (s : Narrow) (a b : UInt32) :
    Calculates c (raw s.bytes) a.toUInt64 (some b.toUInt64) (some (s.eval a b).toUInt64) := by
  refine pair ?_ s.setsDF ?_
  · cases s <;> decide +kernel
  · intro g ha hb
    rw [ha,hb,s.correct,low_of_i32,low_of_i32]

theorem Handles.binOp (s : BinOp) : Handles c (Slot.source s) := by
  refine Handles.binary (Native.alu64 s) (by cases s <;> intro _ _ <;> rfl) rfl
    (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w left right
  obtain ⟨a,rfl⟩ := Fuel.type_i64 left
  obtain ⟨b,rfl⟩ := Fuel.type_i64 right
  refine .ok (val := .i64 (Slot.result s a b)) ?_ (.i64 _) (Calculates.binOp s a b)
  intro prog cs calls
  cases s
  · exact .addI64
  · exact .subI64
  · exact .mulI64
  · exact .andI64
  · exact .orI64
  · exact .xorI64

theorem Handles.shift (s : ShiftKind) : Handles c s.op := by
  refine Handles.binary (bin .i64 .i64 s.bytes) (by cases s <;> intro _ _ <;> rfl) rfl
    (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w left right
  obtain ⟨a,rfl⟩ := Fuel.type_i64 left
  obtain ⟨b,rfl⟩ := Fuel.type_i64 right
  refine .ok (val := .i64 (s.eval a b)) ?_ (.i64 _) (Calculates.shift s a b)
  intro prog cs calls
  cases s
  · exact .shlI64
  · exact .shrUI64
  · exact .shrSI64

theorem Handles.narrow (s : Narrow) : Handles c s.op := by
  refine Handles.binary (bin .i32 .i32 s.bytes) (by cases s <;> intro _ _ <;> rfl) rfl
    (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w left right
  obtain ⟨a,rfl⟩ := Fuel.type_i32 left
  obtain ⟨b,rfl⟩ := Fuel.type_i32 right
  refine .ok (val := .i32 (s.eval a b)) ?_ (.i32 _) (Calculates.narrow s a b)
  intro prog cs calls
  cases s
  · rw [Narrow.eval,UInt32.add_comm]
    exact .add
  · exact .and

#print axioms Handles.binOp
#print axioms Handles.shift
#print axioms Handles.narrow

end LeanExe.X86.Execution.Sim
