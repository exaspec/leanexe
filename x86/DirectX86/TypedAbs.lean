module

public import DirectX86.TypedBits
public import DirectX86.WordDF

/-! Absolute value is a bitwise operation on the entire IEEE encoding.
The exponent and fraction survive even for NaNs and infinities. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def abs32 : Instr :=
  .arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rax) (.imm 0x7fffffff))) .set)

def abs64 : Instr := .bitOps (.bitModify .btr .b64 (.reg (.low .rax)) (.imm 63))

def clear32 (x : U64) : U64 := (x.setWidth 32 &&& 0x7fffffff#32).setWidth 64

private theorem mantissa (x a b : Nat) :
    x/a%b*a + x%a = x%(a*b) := by
  rw [Nat.mod_mul, Nat.add_comm, Nat.mul_comm (x/a%b)]

theorem abs32_value (x : UInt32) : (f32Abs x).toNat = x.toNat % 2^31 := by
  simp only [f32Abs, IEEE32.abs, IEEE32.encodeFinite, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, IEEE32.exponent, IEEE32.fraction, mantissa]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (show 0 < 2^31 by decide)) (by decide))

theorem abs64_value (x : UInt64) : (f64Abs x).toNat = x.toNat % 2^63 := by
  simp only [f64Abs, IEEE64.abs, IEEE64.encodeFinite, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, IEEE64.exponent, IEEE64.fraction, mantissa]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (show 0 < 2^63 by decide)) (by decide))

theorem clear32_correct (x : UInt64) :
    clear32 x.toBitVec = (f32Abs (low32 x)).toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [clear32, BitVec.toNat_setWidth, BitVec.toNat_and, UInt64.toNat_toBitVec,
    UInt32.toNat_toUInt64, abs32_value, low32]
  rw [show (0x7fffffff#32).toNat = 2^31-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp
  omega

private theorem clear63 (x : U64) :
    x.setBit 63 false = (x.setWidth 63).setWidth 64 := by
  change x ^^^ (((x >>> 63).setWidth 1 ^^^ 0#1).setWidth 64 <<< 63) = _
  rw [BitVec.xor_zero]
  ext i hi
  by_cases eq : i = 63
  · subst i
    simp
  · have lt : i < 63 := by omega
    simp [lt, hi]

theorem clear64_correct (x : UInt64) :
    (show U64 from x.toBitVec).setBit 63 false = (f64Abs x).toBitVec := by
  rw [clear63]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, abs64_value]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (show 0 < 2^63 by decide)) (by decide))

theorem sets32DF : SetsKeepingDF abs32 .rax (fun t => clear32 (t.get .rax)) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_⟩
    rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩
    rfl

private theorem bitFlags {s : WpEnv} {r : Regs} {x : InstrState} {Q : Unit → Regs → InstrState → Prop}
    {b : Bool} (k : ∀ f : Flags, f.df = r.flags.df → Q () {r with flags := f} x) : s.Runs (setBitTestFlags b) r x Q := by
  refine .bind (.done rfl ?_)
  refine .bind (undefineDF fun _ df => ?_)
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact k _ df
  · exact ⟨trivial, fun _ _ => k _ df⟩

def bit63 (b : Bool) : Instr :=
  .bitOps (.bitModify (if b then .bts else .btr) .b64 (.reg (.low .rax)) (.imm 63))

theorem bit63DF (b : Bool) : SetsKeepingDF (bit63 b) .rax (fun t => (t.get .rax).setBit 63 b) := by
  rintro s a x Q k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  cases b <;> exact bitFlags fun _ df => ⟨rfl, _, rfl, k _ df⟩

theorem sets64DF : SetsKeepingDF abs64 .rax (fun t => (t.get .rax).setBit 63 false) :=
  bit63DF false

theorem sets32 : Sets abs32 .rax (fun t => clear32 (t.get .rax)) := sets32DF.sets

theorem sets64 : Sets abs64 .rax (fun t => (t.get .rax).setBit 63 false) := sets64DF.sets

theorem abs32_one : Flat.One .f32Abs := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl

theorem abs64_one : Flat.One .f64Abs := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl

theorem Span.abs32 {ps ts : List ValueType} {text : List Byte} {n off : Nat}
    (room : ps.length+ts.length < n)
    (ok : unaryOK text off (ps.length+ts.length) (ps.length+ts.length) 5 abs32 = true) :
    Span text ps n off (off+21) (.f32 :: ts) (.f32 :: ts) [.f32Abs] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨_, _, tail.push (.f32 (f32Abs (low32 (ws (ps.length+ts.length))))), Holds.change tail.length.ge, ?_,
      Runs.unarySets clear32 (fun x => (f32Abs (low32 x)).toUInt64) sets32 clear32_correct room room ok⟩
    intro α fuel m st host
    rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
    rfl

theorem Span.abs64 {ps ts : List ValueType} {text : List Byte} {n off : Nat}
    (room : ps.length+ts.length < n)
    (ok : unaryOK text off (ps.length+ts.length) (ps.length+ts.length) 5 abs64 = true) :
    Span text ps n off (off+21) (.f64 :: ts) (.f64 :: ts) [.f64Abs] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨_, _, tail.push (.f64 (f64Abs (ws (ps.length+ts.length)))), Holds.change tail.length.ge, ?_,
      Runs.unarySets (fun x => x.setBit 63 false) f64Abs sets64 clear64_correct room room ok⟩
    intro α fuel m st host
    rw [← top.read, state, state, params_keep (Nat.le_add_right _ _), execOne.eq_def]
    rfl

#print axioms Span.abs32
#print axioms Span.abs64

end LeanExe.X86.Native.Typed
