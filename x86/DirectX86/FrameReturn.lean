module

public import DirectX86.BudgetFile

/-! Return through the actual POP R13, POP R12, RET at the end of
every defined function. This rule starts after the stack adjustment. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.FrameExit
open LeanExe.X86.Dispatch LeanExe.X86.Runtime

def tailBytes : List Byte := [0x41, 0x5d, 0x41, 0x5c, 0xc3]

theorem tailOps :
    encodePortably (Encode.baseline .long64 []) (pop .r13) = some [0x41, 0x5d] ∧
    encodePortably (Encode.baseline .long64 []) (pop .r12) = some [0x41, 0x5c] ∧
    encodePortably (Encode.baseline .long64 []) ret = some [0xc3] := by decide +kernel

def ReturnsToCaller (code : List Byte) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat) (r13 r12 target : U64),
    let sp := a.gpr.get .rsp
    a.rip = pc start 0 →
    start + 5 < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .execute start code →
    sp.toNat % 8 = 0 → sp.toNat + 24 ≤ 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .read sp.toNat r13.toBytes →
    PointsTo v.kernel.space X.footprint v.mem .read (sp.toNat + 8) r12.toBytes →
    PointsTo v.kernel.space X.footprint v.mem .read (sp.toNat + 16) target.toBytes →
    target.toNat < 2^47 →
    Reaches X (fun b w =>
      w = v ∧ b.rip = target ∧ b.flags = a.flags ∧
      b.gpr = ((a.gpr.set .r13 r13).set .r12 r12).set .rsp (sp+24)) 3 a v

theorem tail_returns : ReturnsToCaller tailBytes := by
  intro X v a start r13 r12 target sp rip low text align room high nextReg top valid
  obtain ⟨op13, op12, opRet⟩ := tailOps
  have first : Encoded tailBytes 0 2 (pop .r13) := ⟨by decide, op13⟩
  have second : Encoded tailBytes 2 2 (pop .r12) := ⟨by decide, op12⟩
  have last : Encoded tailBytes 4 1 ret := ⟨by decide, opRet⟩
  have fits : start + tailBytes.length < 2^47 := low
  have add8 : (sp + 8#64).toNat = sp.toNat + 8 := by
    change BitVec.toNat sp + 24 ≤ 2^47 at room
    simp [BitVec.toNat_add]
    omega
  have add16 : (sp + 8#64 + 8#64).toNat = sp.toNat + 16 := by
    change BitVec.toNat sp + 24 ≤ 2^47 at room
    simp [BitVec.toNat_add]
    omega
  rw [← add8] at nextReg
  rw [← add16] at top
  refine Dispatch.next text fits first rip fun _ _ _ plain restarts =>
    .pop plain restarts align (by omega) rfl high ?_
  refine Dispatch.next text fits second rfl fun _ _ _ plain restarts =>
    .pop plain restarts (by omega) (by omega) ?_ nextReg ?_
  · simp [IntRegs.set, Table.get_set]
  refine Dispatch.next text fits last rfl fun _ _ _ plain restarts =>
    nearReturn plain restarts (by omega) (by omega) ?_ top valid ?_
  · simp [IntRegs.set, Table.get_set]
  rw [Reaches]
  refine ⟨rfl, rfl, rfl, ?_⟩
  apply Table.ext
  intro i
  by_cases eq : i = .rsp
  · subst i
    simp [IntRegs.set, Table.get_set_self, BitVec.add_assoc]
  · simp [IntRegs.set, Table.get_set, eq]

#print axioms tail_returns

end LeanExe.X86.FrameExit

namespace LeanExe.X86.Native

theorem FrameContract.returns {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore) :
    LeanExe.X86.FrameExit.ReturnsToCaller ((restore.drop 16).map UInt8.toBitVec) := by
  rw [h.refund]
  exact LeanExe.X86.FrameExit.tail_returns

#print axioms FrameContract.returns

end LeanExe.X86.Native

namespace LeanExe.X86.Budget
open LeanExe.X86.Link LeanExe.X86.FrameExit

/-- Use the function boundaries already checked by the budget audit.
The five bytes here come from the executable at its actual code symbol. -/
theorem Guarded.returns {m : Wasm.Module} {o e : Disk} (h : Guarded m o e) :
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    ∀ i fn, m.funcs[i]? = some fn →
      let idx := m.imports.length + i
      ∃ off, entries[idx]? = some off ∧
        let stop := entries[idx+1]?.getD (o.length 1)
        off + 59 ≤ stop ∧ stop ≤ o.length 1 ∧
        ReturnsToCaller ((e.bytes (code + (stop - 5)) 5).map UInt8.toBitVec) := by
  obtain ⟨entries, code, table, pos, _, all⟩ := h
  refine ⟨entries, code, table, pos, fun i fn found => ?_⟩
  obtain ⟨off, entry, len, fit, frame⟩ := all i fn found
  refine ⟨off, entry, len, fit, ?_⟩
  let stop := entries[m.imports.length+i+1]?.getD (o.length 1)
  have room : off + 59 ≤ stop := len
  have run := frame.returns
  change ReturnsToCaller (((e.bytes (code + (stop-21)) 21).drop 16).map UInt8.toBitVec) at run
  rw [e.split _ 16 5, List.drop_left' (by simp [Disk.bytes]),
    show code + (stop - 21) + 16 = code + (stop - 5) by omega] at run
  exact run

#print axioms Guarded.returns

end LeanExe.X86.Budget
