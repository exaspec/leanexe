module

public import DirectX86.TypedALU

/-! Native i32 arithmetic overwrites EAX, clearing the upper 32 bits. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {n off last : Nat} {text : List Byte} {opcode : Instruction} {ps ts : List ValueType}

theorem Encodes.clean {x : UInt64} {v : Value} (h : Encodes .i32 x v) :
    (low32 x).toUInt64 = x := by
  have eq := h.word
  rw [← h.read] at eq
  exact eq

theorem Span.pair32 (f : UInt32 → UInt32 → UInt32)
    (eval : ∀ {α : Type} (x y : UInt32) (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α)
      (args rest : List Value),
      execOne (fuel+1) m st ⟨args, [], .i32 y :: .i32 x :: rest⟩ opcode host =
        .Fallthrough st ⟨args, [], .i32 (f x y) :: rest⟩)
    (run : ∀ (ws : Words), let i := ps.length+ts.length
      (low32 (ws i)).toUInt64 = ws i → (low32 (ws (i+1))).toUInt64 = ws (i+1) →
      Runs text n off last ws (put ws i (f (low32 (ws i)) (low32 (ws (i+1)))).toUInt64)) :
    Span text ps n off last (.i32 :: .i32 :: ts) (.i32 :: ts) [opcode] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons right more =>
    cases more with
    | cons left tail =>
      let i := ps.length + ts.length
      refine ⟨_, _, tail.push (.i32 (f (low32 (ws i)) (low32 (ws (i+1))))), Holds.pair tail.length.ge, ?_,
        run ws left.clean right.clean⟩
      intro α fuel m st host
      rw [← right.read, ← left.read, state, state, params_keep (Nat.le_add_right _ _)]
      exact eval _ _ _ _ _ _ _ _

inductive Narrow where
  | add | and

namespace Narrow

def op : Narrow → Instruction | .add => .add | .and => .and

def bytes : Narrow → List UInt8 | .add => [0x01, 0xc8] | .and => [0x21, 0xc8]

def aluOp : Narrow → AluOp | .add => .add | .and => .and

def instr (s : Narrow) := User.alu s.aluOp .b32 .rax .rcx

def apply (s : Narrow) (a b : U64) : U64 :=
  (s.aluOp.apply (a.setWidth 32) (b.setWidth 32)).setWidth 64

def eval (s : Narrow) (a b : UInt32) : UInt32 :=
  match s with
  | .add => a + b
  | .and => a &&& b

theorem setsDF (s : Narrow) :
    LeanExe.X86.Native.SetsKeepingDF s.instr .rax (fun t => s.apply (t.get .rax) (t.get .rcx)) := by
  rintro _ _ _ _ k r _ rfl
  cases s
  case add => refine ⟨rfl, _, rfl, k _ ?_⟩; rfl
  case and =>
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, k _ ?_⟩; rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩; rfl

theorem sets (s : Narrow) :
    Sets s.instr .rax (fun t => s.apply (t.get .rax) (t.get .rcx)) :=
  (setsDF s).sets

theorem correct (s : Narrow) (a b : UInt64) :
    s.apply a.toBitVec b.toBitVec = (s.eval (low32 a) (low32 b)).toUInt64.toBitVec := by
  cases s <;> apply BitVec.eq_of_toNat_eq <;>
    simp [apply, aluOp, AluOp.apply, eval, low32, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

def checked (s : Narrow) (i : Nat) : Bool :=
  let code := (pairBytes s.bytes i).map UInt8.toBitVec
  code.length == 26 &&
    matchesOp code 0 8 (load .rax (disp i)) &&
    matchesOp code 8 8 (load .rcx (disp (i+1))) &&
    matchesOp code 16 2 s.instr &&
    matchesOp code 18 8 (store (disp i))

end Narrow

theorem Span.narrow (s : Narrow) (room : ps.length+ts.length+1 < n)
    (ok : s.checked (ps.length+ts.length) = true)
    (bytes : sliceOK text off (pairBytes s.bytes (ps.length+ts.length)) = true) :
    Span text ps n off (off+(pairBytes s.bytes (ps.length+ts.length)).length)
      (.i32 :: .i32 :: ts) (.i32 :: ts) [s.op] ts.length 0 := by
  refine pair32 s.eval ?_ ?_
  · intro α x y fuel m st host args rest
    cases s <;> rw [execOne.eq_def]
    · rw [Narrow.eval, UInt32.add_comm]
      rfl
    · rw [Narrow.eval, UInt32.and_comm]
      rfl
  · simp only [Narrow.checked, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨len, left⟩, right⟩, alu⟩, save⟩ := ok
    intro ws i _ _ X base sp a v atA
    exact inside (Interval.of_computes (computePair (fn := s.apply) len left right alu save
      s.sets (s.correct _ _)) room) bytes atA

#print axioms Span.narrow

end LeanExe.X86.Native.Typed
