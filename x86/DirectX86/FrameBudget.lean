module

public import DirectX86.FrameCheck
public import DirectX86.UpdateWord

/-! The instance budget field at offset 32. In the restart model used by
Computes a delayed fault leaves the saved flags untouched. We require
that policy explicitly for these two unlocked memory instructions. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv

namespace LeanExe.X86.Budget
open LeanExe.X86.Native

def restartSafe (h : UserConfig) : Prop :=
  ¬ (h.cfg.profile .flagsBeforeStore).admits true

theorem flagsLast {s : WpEnv} {r : Regs} {x : InstrState} {Q : Unit → Regs → InstrState → Prop}
    {t : Sem Unit} (policy : restartSafe s.config) (k : Q () r x) :
    s.Runs (Sem.whenShown .flagsBeforeStore t) r x Q := by
  refine .bind ?_
  refine ⟨trivial, fun early ok => ?_⟩
  cases early
  · exact k
  · exact absurd ok policy

def debitOp : Instr :=
  .arithmetic (.alu .sub .b64 (.inPlace (.mem .unlocked (UpdateWord.field .rdi)
    (.reg (.low .rax)))) .set)

theorem debitBytes (size : Nat) :
    Slot.matchesOp ((reserveBytes size).map UInt8.toBitVec) 0 4 debitOp = true := by
  exact (by decide +kernel :
    Slot.matchesOp ((reserveBytes 0).map UInt8.toBitVec) 0 4 debitOp = true)

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {addr balance : U64}
    (policy : restartSafe s.config)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (rd : PointsTo s.space s.footprint x.mem .read addr.toNat balance.toBytes)
    (wr : PointsTo s.space s.footprint x.mem .write addr.toNat balance.toBytes)
include policy plain restarts aligned low rd wr

theorem debit (atField : a.gpr.get .rdi + 32 = addr)
    (k : ∀ f : Flags, f.df = a.flags.df → Q { a with flags := f }
      (s.space.store x.mem addr.toNat (balance - a.gpr.get .rax).toBytes)) :
    s.Computes debitOp a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (flagsLast policy ?_)))))
  refine .bind (UpdateWord.update o plain restarts atField aligned low rd wr ?_)
  refine ⟨rfl, _, rfl, k _ ?_⟩
  rfl

theorem credit (charge : Nat) (atField : a.gpr.get .r12 + 32 = addr)
    (k : ∀ f : Flags, f.df = a.flags.df → Q { a with flags := f }
      (s.space.store x.mem addr.toNat (balance + Bits.ofNat 64 charge).toBytes)) :
    s.Computes (refundOp charge) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (flagsLast policy ?_)))))
  refine .bind (UpdateWord.update o plain restarts atField aligned low rd wr ?_)
  refine ⟨rfl, _, rfl, k _ ?_⟩
  rfl

#print axioms debit
#print axioms credit

end LeanExe.X86.Budget
