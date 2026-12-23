module

public import DirectX86.FrameProof
public import DirectX86.SlotOps

/-! Execution of the two context moves and the paired stack adjustments.
The instruction pointers are relative to the 21-byte slices of FrameContract. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo

namespace LeanExe.X86.Native
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def SetsKeepingDF (i : Instr) (g : Gpr) (value : Table Gpr U64 → U64) : Prop :=
  ∀ (s : WpEnv) a x Q,
    (∀ f : Flags, f.df = a.flags.df → Q { a.set g (value a.gpr) with flags := f } x.mem) →
    s.Computes i a x Q

theorem SetsKeepingDF.sets {i : Instr} {g : Gpr} {value : Table Gpr U64 → U64}
    (h : SetsKeepingDF i g value) : Sets i g value :=
  fun s a x Q k => h s a x Q fun f _ => k f

theorem SetsKeepingDF.mov {g src : Gpr} :
    SetsKeepingDF (_root_.X86.Demo.mov g src) g (·.get src) :=
  fun _ _ _ _ k => .movReg (k _ rfl)

theorem SetsKeepingDF.movImm {g : Gpr} {v : U64} :
    SetsKeepingDF (.move (.mov .b64 (.reg (.low g) (.imm v)))) g (fun _ => v) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl⟩

theorem subtractSize (size : Nat) :
    SetsKeepingDF (stackOp .sub size) .rsp (fun g => g.get .rsp - Bits.ofNat 64 size) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨rfl, _, rfl, k _ ?_⟩
  rfl

theorem addSize (size : Nat) :
    SetsKeepingDF (stackOp .add size) .rsp (fun g => g.get .rsp + Bits.ofNat 64 size) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨rfl, _, rfl, k _ ?_⟩
  rfl

theorem contextOps (size : Nat) :
    matchesOp ((reserveBytes size).map UInt8.toBitVec) 8 3 (movReg .r12 .rdi) = true ∧
    matchesOp ((reserveBytes size).map UInt8.toBitVec) 11 3 (movReg .r13 .rsi) = true := by
  exact (by decide +kernel :
    matchesOp ((reserveBytes 0).map UInt8.toBitVec) 8 3 (movReg .r12 .rdi) = true ∧
    matchesOp ((reserveBytes 0).map UInt8.toBitVec) 11 3 (movReg .r13 .rsi) = true)

def allocated (g : Table Gpr U64) (size : Nat) : Table Gpr U64 :=
  ((g.set .r12 (g.get .rdi)).set .r13 (g.get .rsi)).set .rsp (g.get .rsp - Bits.ofNat 64 size)

namespace FrameContract

variable {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    {X : Setting} {a : IntRegs} {v : MachineView} {start : Nat}
include h

theorem allocate (rip : a.rip = pc start 8) (low : start + 21 < 2^47)
    (held : PointsTo v.kernel.space X.footprint v.mem .execute start (reserve.map UInt8.toBitVec)) :
    Reaches X (fun b w => w = v ∧ b.rip = pc start 21 ∧ b.flags.df = a.flags.df ∧ b.gpr = allocated a.gpr size) 3 a v := by
  rw [h.allocation] at held
  have checks := h.encodings
  simp only [frameOps, Bool.and_eq_true] at checks
  obtain ⟨instanceReg, vectorReg⟩ := contextOps size
  refine Slot.step held low instanceReg rip fun _ _ _ _ _ => .movReg ?_
  refine Slot.step held low vectorReg rfl fun _ _ _ _ _ => .movReg ?_
  refine Slot.step held low checks.1.1 rfl fun _ _ _ _ _ => subtractSize size _ _ _ _ fun _ df => ?_
  rw [Reaches]
  exact ⟨rfl, rfl, df, by simp [allocated, IntRegs.set, Table.get_set]⟩

theorem release (rip : a.rip = pc start 9) (low : start + 21 < 2^47)
    (held : PointsTo v.kernel.space X.footprint v.mem .execute start (restore.map UInt8.toBitVec)) :
    Reaches X (fun b w => w = v ∧ b.rip = pc start 16 ∧ b.flags.df = a.flags.df ∧
      b.gpr = a.gpr.set .rsp (a.gpr.get .rsp + Bits.ofNat 64 size)) 1 a v := by
  rw [h.refund] at held
  have checks := h.encodings
  simp only [frameOps, Bool.and_eq_true] at checks
  refine Slot.step held low checks.2 rip fun _ _ _ _ _ => addSize size _ _ _ _ fun _ df => ?_
  exact ⟨rfl, rfl, df, rfl⟩

#print axioms allocate
#print axioms release

end FrameContract
end LeanExe.X86.Native
