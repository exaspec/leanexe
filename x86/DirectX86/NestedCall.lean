module

public import DirectX86.NestedMemory

/-! Close a non-leaf body with the same frame and copies as a leaf.
The body proof can use the remaining budget and the original instance
pointer, and may use the stack below its own slots down to low. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def NestedResult (X : Setting) (a : IntRegs) (v : MachineView) (start k n : Nat)
    (body : List UInt8) (low base p balance : U64) (us : Words)
    (b : IntRegs) (w : MachineView) : Prop :=
  b.rip = pc (start+38) (15*k + body.length) ∧ b.gpr.get .rsp = base ∧
  b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
  Retains a b ∧ NestedMemory X low (base.toNat + 8*n) p v w ∧
  Field X w p balance ∧ ∃ off bytes, Cells X off bytes base n us w

theorem invokeNested {fn : Wasm.Function} {extra : Nat} {low : U64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge steps : Nat}
    {sp base p q balance : U64} {caller args scratch us : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : Checks k) (params : k ≤ m) (space : 0 < m) (room : k < n)
    (below : stop start k body + 21 ≤ low.toNat) (depth : low.toNat ≤ base.toNat)
    (vec : q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (eval : ∀ b w,
      At X (start+38) (window k body) base n (placed scratch args k) (15*k) b w →
      b.gpr.get .r12 = a.gpr.get .rdi →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Outside X base n (activeView v a sp p balance charge) w →
      Reaches X (NestedResult X b w start k n body low base p
        (balance - Bits.ofNat 64 charge) us) steps b w) :
    Reaches X (Success X a v (caller 2).toBitVec p q balance low sp m args (us k))
      (4 + steps + 2*k + 14) a v := by
  have len : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have bound := l.codeField
  have high := l.codeVector
  have stack := l.stack
  have sep := l.vectorStack
  have fieldVec := l.vectorField
  have fieldSp := l.fieldFrame
  have separate := l.entry.separate
  have text : start+38 + (window k body).length ≤ stop start k body := by
    rw [windowLength, stop, exitOffset]
    omega
  have callRun := h.call policy enough l.entry l.valid bound
    (steps := 4 + steps + 2*k) (P := Delivered X a v start k m body low sp p q args (us k))
  suffices middle : ∀ b w,
      entered a v start size charge sp p balance b w →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Cells X (start+17) (reserve.map UInt8.toBitVec) sp 3 (saved a caller) w →
      Reaches X (fun c u => Delivered X a v start k m body low sp p q args (us k) c u ∧
        c.rip = pc (stop start k body) 0 ∧ c.gpr.get .rsp = sp - Bits.ofNat 64 size ∧
        c.gpr.get .r12 + 32 = p ∧ Field X u p (balance - Bits.ofNat 64 charge) ∧
        Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3 (saved a caller) u)
        (4 + steps + 2*k) b w by
    refine (callRun middle).mono ?_
    rintro b w ⟨rip, funds, rsp, r12, r13, c, u, ⟨status, kernel, trace, kept, old, result⟩, rfl, restoreRegs, rax⟩
    refine ⟨rip, rsp, r12, r13, rax.trans status, kernel, trace, funds, kept.restore restoreRegs,
      old.refund result.apart balance, ?_⟩
    have text : start+38 + (window k body).length ≤ p.toNat := by
      rw [windowLength]
      unfold stop exitOffset at bound
      omega
    have delivered := (Outside.budget (p := p) result.apart balance).cells result text fieldVec
    intro i lt access use
    rw [← delivered.address lt]
    exact delivered.data i lt access use
  rintro b _ ⟨rfl, rip, regs⟩ paid savedCells
  obtain ⟨frame, vector, exitCode⟩ := l.mapped len charge
  have rsp : b.gpr.get .rsp = base := by
    simp [regs, allocated, Table.get_set, l.alloc]
  have src : b.gpr.get .rsi = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have resultPtr : b.gpr.get .r13 = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have atCopy : At X (start+38) (window k body) base n scratch 0 b
      (activeView v a sp p balance charge) := ⟨rip, rsp, frame⟩
  refine (arguments k checks.inputs params (Nat.le_of_lt room) vector atCopy
    (by omega) src _ rfl).bind (k := 4 + steps) ?_
  rintro c u ⟨atBody, keep, pre⟩
  have instanceReg : c.gpr.get .r12 = a.gpr.get .rdi := by
    simp [keep .r12 (by decide) (by decide), regs, allocated, Table.get_set]
  refine (eval c u atBody instanceReg (pre.field paid fieldSp.symm) pre).bind (k := 4) ?_
  rintro d z ⟨ip, top, ctx, outPtr, quiet, mem, field, _, _, resultSlots⟩
  have untouched := mem.pre pre depth (by omega)
  have vecNow := untouched.cells vector (by omega) (by omega) (by omega) fieldVec
  have savedExit : Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3
      (saved a caller) (activeView v a sp p balance charge) :=
    ⟨savedCells.apart, by omega, savedCells.aligned, savedCells.room, exitCode, savedCells.data⟩
  have intact := untouched.cells savedExit (by omega) (by omega) (.inr stack) separate.symm
  have slots : Cells X (start+38) (window k body) base n us z :=
    ⟨resultSlots.apart, frame.before, frame.aligned, frame.room, vecNow.text, resultSlots.data⟩
  let preBytes := (argumentsBytes k).map UInt8.toBitVec ++ body.map UInt8.toBitVec
  have width : preBytes.length = 15*k + body.length := by simp [preBytes, argLength]
  have ptr := outPtr.trans ((keep .r13 (by decide) (by decide)).trans resultPtr)
  have lowPc : start+38 + (preBytes.length + 39) < 2^47 := by
    have := l.entry.funds.low
    rw [width]
    unfold stop exitOffset at bound
    omega
  refine (result checks.output room space slots vecNow ptr top preBytes []
    (by simp [preBytes, window]) (by rw [width]; exact ip) lowPc).mono ?_
  rintro e y ⟨next, after, _, data, out⟩
  have retained : Retains d e := by
    rintro g (rfl | rfl | rfl | rfl) <;> simp [after, Table.get_set]
  have old : CallerMemory X low sp p q v y := by
    have debit := Outside.budget (X := X) (p := p) l.frame.apart (balance - Bits.ofNat 64 charge)
    have saves := Outside.saves (X := X) (sp := sp) a
      (v := rewritten v p (balance - Bits.ofNat 64 charge)) l.frame.apart l.entry.cells.room
    intro access loc bytes held range budget dest
    exact out.keep (untouched.keep (saves.keep (debit.keep held budget) (by omega))
      (by omega) budget) dest
  rw [width] at next
  refine ⟨⟨by simp [after, Table.get_set], out.kernel.trans untouched.kernel,
    out.trace.trans untouched.trace,
    (((Retains.allocate regs).trans keep.retains).trans quiet).trans retained, old, data⟩,
    next, ?_, ?_, out.field field (by omega), out.cells intact (by omega) (by omega)⟩
  · simp [after, Table.get_set, top, l.alloc]
  · simpa [after, Table.get_set, ctx, instanceReg] using l.entry.field

#print axioms invokeNested

end LeanExe.X86.Copy
