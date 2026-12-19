module

public import DirectX86.PreparedCall
public import DirectX86.StackInvoke

/-! A CALL followed by a verified callee returns to the next instruction
with the caller's original RSP and nonvolatile registers. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {X : Setting} {a b c : IntRegs} {v w u : MachineView} {site start : Nat}
  {offset sp base p q balance low : U64} {code : List Byte} {caller args scratch : Words}
  {exe : Disk} {pos len size n m charge k steps idx : Nat} {mod : Wasm.Module} {y : UInt64}

def Returned (X : Setting) (a : IntRegs) (v : MachineView) (next : U64) (p q balance low : U64)
    (m : Nat) (args : Words) (y : UInt64) (c : IntRegs) (u : MachineView) : Prop :=
  c.rip = next ∧ c.gpr.get .rsp = a.gpr.get .rsp ∧
    c.gpr.get .r12 = a.gpr.get .r12 ∧ c.gpr.get .r13 = a.gpr.get .r13 ∧ Retains a c ∧
    c.gpr.get .rax = 0 ∧ u.kernel = v.kernel ∧ u.trace = v.trace ∧ Budget.Field X u p balance ∧
    (∀ i, i < m → ∀ access : AccessKind, access = .read ∨ access = .write →
      PointsTo u.kernel.space X.footprint u.mem access
        (q.toNat + 8*i) (Bits.toBytes (put args 0 y i).toBitVec)) ∧
    ∀ {access : AccessKind} {loc : Nat} {bytes : List Byte},
      PointsTo v.kernel.space X.footprint v.mem access loc bytes →
      (loc + bytes.length ≤ low.toNat ∨ (a.gpr.get .rsp).toNat ≤ loc) →
      (loc + bytes.length ≤ p.toNat ∨ p.toNat + 8 ≤ loc) →
      (loc + bytes.length ≤ q.toNat ∨ q.toNat + 8 ≤ loc) →
      PointsTo u.kernel.space X.footprint u.mem access loc bytes

def Resumed (X : Setting) (a : IntRegs) (v : MachineView) (site : Nat) :=
  Returned X a v (pc site 5)

theorem PreparedCall.resume (ready : PreparedCall exe pos len size n X a v start m sp base p q
    balance caller args scratch) (entered : EnteredCall X a v sp b w) (bottom : low.toNat ≤ base.toNat)
    (done : Copy.Success X b w ((returnSlot caller site) 2).toBitVec p q balance low sp m args y c u) :
    Resumed X a v site p q balance low m args y c u := by
  obtain ⟨rip, rsp, r12, r13, status, kernel, trace, field, kept, mem, data⟩ := done
  obtain ⟨regs, outside⟩ := entered
  refine ⟨rip, ?_, ?_, ?_, ?_, status, kernel.trans outside.kernel, trace.trans outside.trace,
    field, data, ?_⟩
  · rw [rsp, regs, Table.get_set_self, ready.rsp, BitVec.add_assoc]; rfl
  · simp [r12, regs, Table.get_set]
  · simp [r13, regs, Table.get_set]
  · refine Retains.trans (b := b) ?_ kept
    rintro g (rfl | rfl | rfl | rfl) <;> simp [regs, Table.get_set]
  intro access loc bytes held stack budget vector
  have room := ready.saves.room
  have fits := ready.stack
  have top : (a.gpr.get .rsp).toNat = sp.toNat + 24 := by
    rw [ready.rsp]
    change BitVec.toNat sp + 8*3 < 2^47 at room
    simp [BitVec.toNat_add]
    omega
  exact mem (outside.keep held (by omega)) (by omega) budget vector

theorem RunsLinked.invoke (f : RunsLinked exe pos len size charge k n steps mod idx)
    (siteOp : DirectCall X a v site start offset code)
    (ready : PreparedCall exe pos len size n X a v start m sp base p q balance caller args scratch)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat)
    (count : k ≤ m) (space : 0 < m) :
    Reaches X (fun c u => ∃ y : UInt64,
      Resumed X a v site p q balance base m args y c u ∧
      ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
        Wasm.run (fuel+1) mod idx st (arguments k args).reverse host = .Success [.i64 y] st)
      (steps+1) a v := by
  refine (ready.enter siteOp).bind ?_
  rintro b w ⟨entered, mapped⟩
  obtain ⟨y, native, source⟩ := f mapped policy enough count space
  exact native.mono fun _ _ done => ⟨y, ready.resume entered (Nat.le_refl _) done, source⟩

#print axioms PreparedCall.resume
#print axioms RunsLinked.invoke

end LeanExe.X86.Link
