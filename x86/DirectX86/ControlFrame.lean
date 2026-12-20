module

public import DirectX86.ControlSpan
public import DirectX86.StageFlow

/-! A machine call whose body can execute a data-dependent number of
instructions. The only writable region of this body is its slot array. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def BodyPath (X : Setting) (start k n : Nat) (base : U64) (ws : Words)
    (body : List UInt8) (y : UInt64) : Prop :=
  ∀ b w, At X (start+38) (window k body) base n ws (15*k) b w →
    Path X (fun c u => ∃ us, us k = y ∧
      Control.Arrived X (start+38) (window k body) base n us (15*k+body.length) b w c u) b w

theorem invokePath {fn : Wasm.Function} {extra : Nat} {y : UInt64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : Checks k) (params : k ≤ m) (space : 0 < m) (room : k < n)
    (run : BodyPath X start k n base (placed scratch args k) body y) :
    Path X (Success X a v (caller 2).toBitVec p q balance base sp m args y) a v := by
  have len : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have bound := l.codeField
  have high := l.codeVector
  have fit := l.codeFrame
  have stack := l.stack
  have sep := l.vectorStack
  have fieldVec := l.vectorField
  have fieldSp := l.fieldFrame
  refine .more (h.admitted policy enough l.entry) ?_
  rintro b _ ⟨⟨rfl, rip, regs⟩, paid, savedCells⟩
  obtain ⟨frame, vector, exitCode⟩ := l.mapped len charge
  have rsp : b.gpr.get .rsp = base := by simp [regs, allocated, Table.get_set, l.alloc]
  have src : b.gpr.get .rsi = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have resultPtr : b.gpr.get .r13 = q := by simp [regs, allocated, Table.get_set, l.pointer]
  have dest : b.gpr.get .r12 + 32 = p := by
    simpa [regs, allocated, Table.get_set] using l.entry.field
  have atCopy : At X (start+38) (window k body) base n scratch 0 b
      (activeView v a sp p balance charge) := ⟨rip, rsp, frame⟩
  have endLow : start+38 + exitOffset k body < 2^47 := by
    have := l.entry.funds.low
    unfold stop at bound
    omega
  have text : start+38 + (window k body).length ≤ stop start k body := by
    rw [windowLength, stop, exitOffset]
    omega
  refine (path_of_reaches (arguments k checks.inputs params (Nat.le_of_lt room) vector atCopy
    (by omega) src _ rfl)).bind ?_
  rintro c u ⟨init, copyRegs, writes⟩
  refine (run c u init).bind ?_
  rintro d z ⟨us, rfl, ⟨ip, top, cells⟩, kept, memory⟩
  have stable := writes.trans memory
  have vectorNow := stable.cells vector (by omega) (by omega)
  have outPtr := (kept .r13 (by decide) (by decide)).trans
    ((copyRegs .r13 (by decide) (by decide)).trans resultPtr)
  let pre := (argumentsBytes k).map UInt8.toBitVec ++ body.map UInt8.toBitVec
  have width : pre.length = 15*k + body.length := by simp [pre, argLength]
  refine .more (result checks.output room space cells vectorNow outPtr top pre []
    (by simp [pre, window]) (by rw [width]; exact ip) (by rw [width]; exact endLow)) ?_
  rintro e j ⟨next, after, _, data, out⟩
  have funds := out.field (stable.field paid (by omega)) (by omega)
  have atTail : Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3
      (saved a caller) (activeView v a sp p balance charge) :=
    ⟨savedCells.apart, by omega, savedCells.aligned, savedCells.room, exitCode, savedCells.data⟩
  have intact := stable.cells atTail (by omega) (.inr stack)
  have restored := out.cells intact (by omega) (by omega)
  have same : Retains d e := by
    rintro g (rfl | rfl | rfl | rfl) <;> simp [after, Table.get_set]
  have saved := (((Retains.allocate regs).trans copyRegs.retains).trans kept.retains).trans same
  rw [width] at next
  refine .more (h.finish policy l.entry.rsp l.entry.room l.valid (start := stop start k body)
    (a := e) next ?_ ?_ bound l.entry.separate restored funds) ?_
  · simp [after, Table.get_set, top, l.alloc]
  · simp [after, Table.get_set, kept .r12 (by decide) (by decide),
      copyRegs .r12 (by decide) (by decide)]
    exact dest
  rintro f _ ⟨rfl, refunded, target, ret⟩
  have old : CallerMemory X base sp p q v j := CallerMemory.call l.frame.apart l.entry.cells.room stack stable out
  refine .done ⟨target, ?_, ?_, ?_, ?_, out.kernel.trans stable.kernel,
    out.trace.trans stable.trace, refunded, saved.restore ret, old.refund data.apart balance, ?_⟩
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set]
  · simp [ret, returned, Table.get_set, after]
  · have delivered := (Outside.budget (p := p) data.apart balance).cells data (by omega) fieldVec
    intro i lt access use
    rw [← delivered.address lt]
    exact delivered.data i lt access use

#print axioms invokePath

end LeanExe.X86.Copy
