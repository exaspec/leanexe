module

public import DirectX86.NestedCall
public import DirectX86.ControlSpan
public import DirectX86.StageFlow

/-! A caller can descend below its frame, touch the budget field and
return along a variable-length native path. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

theorem invokeNestedPath {fn : Wasm.Function} {extra : Nat} {low : U64} {y : UInt64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k r n m size charge : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore r)
    (checks : Checks k r) (params : k ≤ m) (space : 0 < m) (room : r < n) (slotsFit : k ≤ r)
    (below : stop start k body + 21 ≤ low.toNat) (depth : low.toNat ≤ base.toNat)
    (vec : q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (eval : ∀ b w,
      At X (start+38) (window k body r) base n (placed scratch args k) (15*k) b w →
      b.gpr.get .r12 = a.gpr.get .rdi →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Outside X base n (activeView v a sp p balance charge) w →
      Path X (fun d z => ∃ us, us r = y ∧ NestedResult X b w start k n body low base p
        (balance - Bits.ofNat 64 charge) us d z) b w) :
    Path X (Success X a v (caller 2).toBitVec p q balance low sp m args y) a v := by
  have len : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have bound := l.codeField
  have high := l.codeVector
  have stack := l.stack
  have sep := l.vectorStack
  have fieldVec := l.vectorField
  have fieldSp := l.fieldFrame
  have separate := l.entry.separate
  have text : start+38 + (window k body r).length ≤ stop start k body := by
    rw [windowLength, stop, exitOffset]
    omega
  refine .more (h.admitted policy enough l.entry) ?_
  rintro b _ ⟨⟨rfl, rip, regs⟩, _, paid, savedCells⟩
  obtain ⟨frame, vector, exitCode⟩ := l.mapped len charge
  have rsp : b.gpr.get .rsp = base := by
    simp [regs, allocated, Table.get_set, l.alloc]
  have src : b.gpr.get .rsi = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have resultPtr : b.gpr.get .r13 = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have atCopy : At X (start+38) (window k body r) base n scratch 0 b
      (activeView v a sp p balance charge) := ⟨rip, rsp, frame⟩
  refine (path_of_reaches (arguments k checks.inputs params (slotsFit.trans (Nat.le_of_lt room)) vector atCopy
    (by omega) src _ rfl)).bind ?_
  rintro c u ⟨atBody, keep, pre⟩
  have instanceReg : c.gpr.get .r12 = a.gpr.get .rdi := by
    simp [keep .r12 (by decide) (by decide), regs, allocated, Table.get_set]
  refine (eval c u atBody instanceReg (pre.field paid fieldSp.symm) pre).bind ?_
  rintro d z ⟨us, rfl, ip, top, ctx, outPtr, quiet, mem, field, _, _, resultSlots⟩
  have untouched := mem.pre pre depth (by omega)
  have vecNow := untouched.cells vector (by omega) (by omega) (by omega) fieldVec
  have savedExit : Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3
      (saved a caller) (activeView v a sp p balance charge) :=
    ⟨savedCells.apart, by omega, savedCells.aligned, savedCells.room, exitCode, savedCells.data⟩
  have intact := untouched.cells savedExit (by omega) (by omega) (.inr stack) separate.symm
  have slots : Cells X (start+38) (window k body r) base n us z :=
    ⟨resultSlots.apart, frame.before, frame.aligned, frame.room, vecNow.text, resultSlots.data⟩
  let preBytes := (argumentsBytes k).map UInt8.toBitVec ++ body.map UInt8.toBitVec
  have width : preBytes.length = 15*k + body.length := by simp [preBytes, argLength]
  have ptr := outPtr.trans ((keep .r13 (by decide) (by decide)).trans resultPtr)
  have lowPc : start+38 + (preBytes.length + 39) < 2^47 := by
    have := l.entry.funds.low
    rw [width]
    unfold stop exitOffset at bound
    omega
  refine .more (result checks.output room space slots vecNow ptr top preBytes []
    (by simp [preBytes, window]) (by rw [width]; exact ip) lowPc) ?_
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
  have restored := out.cells intact (by omega) (by omega)
  have funds := out.field field (by omega)
  have saved := (((Retains.allocate regs).trans keep.retains).trans quiet).trans retained
  rw [width] at next
  refine .more (h.finish policy l.entry.rsp l.entry.room l.valid (start := stop start k body)
    (a := e) next ?_ ?_ bound l.entry.separate restored funds) ?_
  · simp [after, Table.get_set, top, l.alloc]
  · simpa [after, Table.get_set, ctx, instanceReg] using l.entry.field
  rintro f _ ⟨rfl, refunded, target, _, ret⟩
  refine .done ⟨target, ?_, ?_, ?_, ?_, out.kernel.trans untouched.kernel,
    out.trace.trans untouched.trace, refunded, saved.restore ret, old.refund data.apart balance, ?_⟩
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set, after]
  · have delivered := (Outside.budget (p := p) data.apart balance).cells data (by omega) fieldVec
    intro i lt access use
    rw [← delivered.address lt]
    exact delivered.data i lt access use

#print axioms invokeNestedPath

end LeanExe.X86.Copy
