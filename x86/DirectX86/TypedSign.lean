module

public import DirectX86.TypedNarrow

/-! MOVSX EAX, AL sign-extends the byte to 32 bits, then zero-extends
the result to the machine word. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def signByte : Instr := .move (.extend .signed .b32 .rax .b8 (.reg (.low .rax)))

def extendByte (x : U64) := ((x.setWidth 8).signExtend 32).setWidth 64

def signed8 (x : UInt32) := (Int32.ofInt (Wasm.signExtend (x.toNat % 256) 8)).toUInt32

theorem byte_result (x : UInt64) :
    extendByte x.toBitVec = (signed8 (low32 x)).toUInt64.toBitVec := by
  have eq : (x.toBitVec.setWidth 8).toInt = Wasm.signExtend ((low32 x).toNat % 256) 8 := by
    simp [BitVec.toInt, BitVec.toNat_setWidth, low32, Wasm.signExtend]
    split <;> split <;> omega
  rw [extendByte, BitVec.signExtend, eq]
  rfl

theorem signedMove {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set .rax (extendByte (a.gpr.get .rax))) x.mem) :
    s.Computes signByte a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Span.sign {ps ts : List ValueType} {text : List Byte} {n off : Nat}
    (room : ps.length+ts.length < n)
    (ok : unaryOK text off (ps.length+ts.length) (ps.length+ts.length) 3 signByte = true) :
    Span text ps n off (off+19) (.i32 :: ts) (.i32 :: ts) [.extend8S] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨_, _, tail.push (.i32 (signed8 (low32 (ws (ps.length+ts.length))))), Holds.change tail.length.ge, ?_,
      Runs.unary extendByte (fun x => (signed8 (low32 x)).toUInt64)
        signedMove byte_result room room ok⟩
    intro α fuel m st host
    rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
    rfl

#print axioms Span.sign

end LeanExe.X86.Native.Typed
