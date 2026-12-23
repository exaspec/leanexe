module

public import DirectX86.FrameFinish

/-! Execute the common allocation sequence from the successful budget
comparison through the subtraction from RSP. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.FrameContract
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.FrameEntry LeanExe.X86.Budget

variable {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8} {X : Setting} {v : MachineView}
    {start n : Nat} {sp p balance : U64} {a : IntRegs} {ws : Words}

def activeView (v : MachineView) (a : IntRegs) (sp p balance : U64) (charge : Nat) :=
  savedView (rewritten v p (balance - Bits.ofNat 64 charge)) sp a

theorem startFrame (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config)
    (room : 3 ≤ n) (rip : a.rip = pc start 0)
    (rsp : a.gpr.get .rsp = sp + 16) (rax : a.gpr.get .rax = Bits.ofNat 64 charge)
    (field : a.gpr.get .rdi + 32 = p)
    (before : start + 21 ≤ p.toNat) (separate : p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat)
    (cells : Cells X start (reserve.map UInt8.toBitVec) sp n ws v)
    (balanceAt : Field X v p balance) :
    Reaches X (fun b w =>
      w = activeView v a sp p balance charge ∧
      Field X w p (balance - Bits.ofNat 64 charge) ∧
      Cells X start (reserve.map UInt8.toBitVec) sp n (saved a ws) w ∧
      b.rip = pc start 21 ∧ b.flags.df = a.flags.df ∧ b.gpr = allocated (a.gpr.set .rsp sp) size) 6 a v := by
  let left := balance - Bits.ofNat 64 charge
  have low : start + 21 < 2^47 := Nat.lt_of_le_of_lt before balanceAt.low
  have len : (reserve.map UInt8.toBitVec).length = 21 := by rw [h.allocation]; rfl
  have changed := preserve cells (p := p) (by rw [len]; exact before) separate left
  have debitField := balanceAt.replace cells.apart left
  have first := debitField.afterSlot (sp := sp) (i := 1) cells.apart
    (by rw [cells.address (by omega : 1 < n)]; omega)
    (UInt64.ofBitVec (a.gpr.get .r12))
  have second := first.afterSlot (sp := sp) (i := 0) cells.apart
    (by rw [cells.address (by omega : 0 < n)]; omega)
    (UInt64.ofBitVec (a.gpr.get .r13))
  have held := cells.text
  rw [h.allocation] at held
  refine Slot.step held low (debitBytes size) rip fun _ _ _ plain restarts =>
    debit policy plain restarts balanceAt.aligned balanceAt.low balanceAt.read balanceAt.write
      field fun flags df => ?_
  change Reaches _ _ 5 { a with rip := pc start 4, flags := flags }
    (rewritten v p (balance - a.gpr.get .rax))
  rw [rax]
  let paid := { a with rip := pc start 4, flags := flags }
  have save := h.saves X (rewritten v p left) paid start
    ((reserve.take 4).map UInt8.toBitVec) ((reserve.drop 8).map UInt8.toBitVec) sp n ws
  rw [h.allocation] at save changed
  refine (save room rfl rsp changed).bind (k := 3) ?_
  rintro b w ⟨⟨next, _, intact⟩, regs, sameFlags, same⟩
  have after : Cells X start (reserve.map UInt8.toBitVec) sp n (saved a ws) w := by
    rw [h.allocation]
    exact intact
  refine (h.allocate (a := b) next low after.text).mono ?_
  rintro c _ ⟨rfl, pc', df', regs'⟩
  refine ⟨same, ?_, after, pc', df'.trans ((congrArg Flags.df sameFlags).trans df), ?_⟩
  · rw [same]
    exact second
  · rw [regs', regs]

#print axioms startFrame

end LeanExe.X86.Native.FrameContract
