module

public import DirectX86.FrameStart

/-! A calling rule from the actual function entry back to the caller.
The continuation proves the function-specific code, including the copies,
and supplies its own postcondition about the registers and memory. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.FrameContract
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.FrameEntry LeanExe.X86.Budget

variable {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8} {X : Setting} {v : MachineView}
    {start stop n : Nat} {sp p balance : U64} {a : IntRegs} {ws : Words}

def entered (a : IntRegs) (v : MachineView) (start size charge : Nat) (sp p balance : U64)
    (b : IntRegs) (w : MachineView) : Prop :=
  w = activeView v a sp p balance charge ∧ b.rip = pc start 38 ∧
  b.gpr = allocated ((a.gpr.set .rax (Bits.ofNat 64 charge)).set .rsp sp) size

structure Entry (X : Setting) (v : MachineView) (a : IntRegs) (start n : Nat)
    (sp p balance : U64) (ws : Words) (guardBytes reserve : List UInt8) : Prop where
  rip : a.rip = pc start 0
  rsp : a.gpr.get .rsp = sp + 16
  instanceLow : (a.gpr.get .rdi).toNat + 40 ≤ 2^47
  field : a.gpr.get .rdi + 32 = p
  before : start + 38 ≤ p.toNat
  separate : p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat
  room : 3 ≤ n
  guardCode : PointsTo v.kernel.space X.footprint v.mem .execute start (guardBytes.map UInt8.toBitVec)
  cells : Cells X (start+17) (reserve.map UInt8.toBitVec) sp n ws v
  funds : Field X v p balance

theorem admitted (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (init : Entry X v a start n sp p balance ws guardBytes reserve) :
    Reaches X (fun b w =>
      entered a v start size charge sp p balance b w ∧ b.flags.df = a.flags.df ∧
      Field X w p (balance - Bits.ofNat 64 charge) ∧
      Cells X (start+17) (reserve.map UInt8.toBitVec) sp n (saved a ws) w) 9 a v := by
  have atSlot : p.toNat = (a.gpr.get .rdi).toNat + 32 := by
    rw [← init.field]
    simp [BitVec.toNat_add]
    have fits := init.instanceLow
    change BitVec.toNat (a.gpr.get .rdi) + 40 ≤ 2 ^ 47 at fits
    omega
  have align := init.funds.aligned
  have low := init.funds.low
  have bound := init.before
  have pass := Nat.not_lt.mpr enough
  have guardRun := h.admission X v a start balance 0 init.rip (by omega)
    init.guardCode init.instanceLow (by omega) (atSlot ▸ init.funds.read) (fun lt => absurd lt pass)
  rw [ite_eq_right pass] at guardRun
  refine guardRun.bind (k := 6) ?_
  rintro b _ ⟨rfl, df, ok⟩
  rw [ite_eq_right pass] at ok
  obtain ⟨rip, regs⟩ := ok
  refine (h.startFrame (a := b) policy init.room rip
    (by simp [regs, Table.get_set, init.rsp]) (by simp [regs, Table.get_set])
    (by simpa [regs, Table.get_set] using init.field) bound init.separate init.cells init.funds).mono ?_
  rintro c w ⟨view, funds, cells, next, df', out⟩
  refine ⟨⟨?_, next, by rw [out, regs]⟩, df'.trans df, funds, ?_⟩
  · simpa [activeView, savedView, regs, Table.get_set] using view
  · simpa [saved, regs, Table.get_set] using cells

#print axioms admitted

/-- The function-specific interval includes the argument and result copies.
Its postcondition P can describe status, memory and the argument vector. -/
theorem call (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (init : Entry X v a start n sp p balance ws guardBytes reserve)
    (valid : (ws 2).toBitVec.toNat < 2^47)
    (before : stop + 21 ≤ p.toNat)
    {steps : Nat} {P : IntRegs → MachineView → Prop}
    (body : ∀ b w,
      entered a v start size charge sp p balance b w →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Cells X (start+17) (reserve.map UInt8.toBitVec) sp n (saved a ws) w →
      Reaches X (fun c u => P c u ∧ c.rip = pc stop 0 ∧
        c.gpr.get .rsp = sp - Bits.ofNat 64 size ∧ c.gpr.get .r12 + 32 = p ∧
        Field X u p (balance - Bits.ofNat 64 charge) ∧
        Cells X stop (restore.map UInt8.toBitVec) sp n (saved a ws) u) steps b w) :
    Reaches X (fun d z =>
      d.rip = (ws 2).toBitVec ∧ Field X z p balance ∧
      d.gpr.get .rsp = a.gpr.get .rsp + 8 ∧
      d.gpr.get .r12 = a.gpr.get .r12 ∧ d.gpr.get .r13 = a.gpr.get .r13 ∧
      ∃ c u, P c u ∧ z = rewritten u p balance ∧ d.gpr = returned a c.gpr ∧
        d.gpr.get .rax = c.gpr.get .rax) (steps + 14) a v := by
  rw [show steps + 14 = (5 + steps) + 9 by omega]
  refine (h.admitted policy enough init).bind ?_
  rintro b w ⟨atBody, _, debit, caller⟩
  refine (body b w atBody debit caller).bind ?_
  rintro c u ⟨done, rip, rsp, field, paid, cells⟩
  refine (h.finish policy init.rsp init.room valid rip rsp field before init.separate cells paid).mono ?_
  rintro d z ⟨view, funds, target, _, regs⟩
  refine ⟨target, funds, ?_, ?_, ?_, c, u, done, view, regs, ?_⟩
  all_goals simp [regs, returned, Table.get_set]

#print axioms call

end LeanExe.X86.Native.FrameContract
