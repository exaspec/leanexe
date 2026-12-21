module

public import DirectX86.MaskShift

/-! The count in CL is masked to six bits. An arithmetic right shift
replicates the sign bit. The caller cannot depend on the flags. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Loop

inductive ShiftKind where
  | left | logical | signed

namespace ShiftKind

def op : ShiftKind → Wasm.Instruction
  | .left => .shlI64
  | .logical => .shrUI64
  | .signed => .shrSI64

def bytes : ShiftKind → List UInt8
  | .left => [0x48, 0xd3, 0xe0]
  | .logical => [0x48, 0xd3, 0xe8]
  | .signed => [0x48, 0xd3, 0xf8]

def instr : ShiftKind → Instr
  | .left => .shift (.shift .shl .b64 (.inPlace (.reg (.low .rax))) .cl .set)
  | .logical => shr
  | .signed => .shift (.shift .sar .b64 (.inPlace (.reg (.low .rax))) .cl .set)

def apply (s : ShiftKind) (a b : U64) : U64 :=
  match s with
  | .left => a <<< min (amount b) 64
  | .logical => a >>> amount b
  | .signed => BitVec.sshiftRight a (amount b)

private theorem loose {s : WpEnv} {r : Regs} {x : InstrState} {Q : Bool → Regs → InstrState → Prop}
    (k : ∀ b, Q b r x) : s.Runs (Sem.shows .sarFreesOverflow) r x Q := by
  exact ⟨trivial, fun _ _ => k _⟩

theorem shiftDF (s : ShiftKind) :
    LeanExe.X86.Native.SetsKeepingDF s.instr .rax (fun t => s.apply (t.get .rax) (t.get .rcx)) := by
  cases s
  case logical => exact Loop.shiftDF
  all_goals
    rintro s a x Q k r _ rfl
    refine .bind (.done rfl ?_)
    refine .bind (.done rfl ?_)
    refine .bind (.done (when_false ?_) ?_)
    · exact Bool.and_false _
    refine .bind (.done rfl ?_)
    rw [Sem.when]
    split
    · first
      | exact .bind (.done rfl (.bind (.done rfl (undefineDF fun _ df => ⟨rfl, _, rfl, k _ df⟩))))
      | exact .bind (loose fun _ => .bind (.done rfl (undefineDF fun _ df => ⟨rfl, _, rfl, k _ df⟩)))
    · exact ⟨rfl, _, rfl, k _ rfl⟩

theorem shift (s : ShiftKind) :
    Sets s.instr .rax (fun t => s.apply (t.get .rax) (t.get .rcx)) :=
  (shiftDF s).sets

def eval (s : ShiftKind) (a b : UInt64) : UInt64 :=
  match s with
  | .left => a <<< (b % 64)
  | .logical => a >>> (b % 64)
  | .signed => UInt64.ofNat (BitVec.sshiftRight a.toBitVec (b % 64).toNat).toNat

theorem correct (s : ShiftKind) (a b : UInt64) :
    s.apply a.toBitVec b.toBitVec = (s.eval a b).toBitVec := by
  cases s with
  | logical => exact shifted_eq a b
  | left =>
    have small : b.toNat % 64 ≤ 64 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    apply BitVec.eq_of_toNat_eq
    simp [apply, eval, amount_eq, Nat.min_eq_left small, BitVec.toNat_shiftLeft]
  | signed =>
    simp [apply, eval, amount_eq]

#print axioms shift
#print axioms correct

end ShiftKind
end LeanExe.X86.Slot
