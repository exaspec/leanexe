module

public import DirectX86.FrameField

/-! The common success and trap exit. Refund exactly the entry charge,
release the local frame, recover the caller's registers and return. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.FrameContract
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.FrameEntry LeanExe.X86.Budget

variable {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8} {X : Setting} {v : MachineView}
    {start n : Nat} {sp p balance : U64} {entry a : IntRegs} {ws : Words}

def returned (entry : IntRegs) (g : Table Gpr U64) : Table Gpr U64 :=
  ((g.set .r13 (entry.gpr.get .r13)).set .r12 (entry.gpr.get .r12)).set
    .rsp (entry.gpr.get .rsp + 8)

theorem finish (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config)
    (initial : entry.gpr.get .rsp = sp + 16)
    (room : 3 ≤ n) (valid : (ws 2).toBitVec.toNat < 2^47)
    (rip : a.rip = pc start 0) (rsp : a.gpr.get .rsp = sp - Bits.ofNat 64 size)
    (field : a.gpr.get .r12 + 32 = p)
    (before : start + 21 ≤ p.toNat) (separate : p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat)
    (cells : Cells X start (restore.map UInt8.toBitVec) sp n (saved entry ws) v)
    (paid : Field X v p (balance - Bits.ofNat 64 charge)) :
    Reaches X (fun b w =>
      w = rewritten v p balance ∧ Field X w p balance ∧
      b.rip = (ws 2).toBitVec ∧ b.flags.df = a.flags.df ∧ b.gpr = returned entry a.gpr) 5 a v := by
  have checks := h.encodings
  simp only [frameOps, Bool.and_eq_true] at checks
  have bytes := cells.text
  rw [h.refund] at bytes
  have low : start + 21 < 2^47 := by
    have := paid.low
    omega
  have length : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have changed := preserve cells (p := p) (by rw [length]; exact before) separate balance
  have refunded := paid.replace cells.apart balance
  refine Slot.step bytes low checks.1.2 rip fun _ _ _ plain restarts =>
    credit policy plain restarts paid.aligned paid.low paid.read paid.write charge field fun flags df => ?_
  rw [BitVec.sub_add_cancel]
  refine (h.release (a := { a with rip := pc start 9, flags := flags })
    rfl low changed.text).bind (k := 3) ?_
  rintro b _ ⟨rfl, next, released, regs⟩
  have restored : b.gpr.get .rsp = sp := by
    simp [regs, Table.get_set, rsp, BitVec.sub_add_cancel]
  have len : ((restore.drop 16).map UInt8.toBitVec).length = 5 := by rw [h.refund]; rfl
  have tail := changed.text.drop 16
  rw [← List.map_drop] at tail
  have endCells : Cells X (start+16) ((restore.drop 16).map UInt8.toBitVec)
      sp n (saved entry ws) (rewritten v p balance) :=
    ⟨changed.apart, by have := changed.before; rw [len]; omega, changed.aligned, changed.room, tail, changed.data⟩
  refine (resume h.returns len room initial ⟨next, restored, endCells⟩ valid).mono ?_
  rintro c _ ⟨rfl, target, sameFlags, out⟩
  refine ⟨rfl, refunded, target, (congrArg Flags.df sameFlags).trans (released.trans df), ?_⟩
  rw [out, regs, returned]
  apply Table.ext
  intro g
  by_cases isSp : g = .rsp <;> simp [Table.get_set, isSp]

#print axioms finish

end LeanExe.X86.Native.FrameContract
