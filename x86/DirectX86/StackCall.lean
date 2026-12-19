module

public import DirectX86.CallLayout
public import DirectX86.BodyWindow
public import DirectX86.CallerMemory

/-! A complete call, including the copies, for an accepted stack body.
The only program-specific semantic premise is the body interval. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def Delivered (X : Setting) (a : IntRegs) (v : MachineView) (start k m : Nat) (body : List UInt8)
    (low sp p q : U64) (args : Words) (y : UInt64) (b : IntRegs) (w : MachineView) : Prop :=
  b.gpr.get .rax = 0 ∧ w.kernel = v.kernel ∧ w.trace = v.trace ∧
    Retains a b ∧ CallerMemory X low sp p q v w ∧
    Cells X (start+38) (window k body) q m (put args 0 y) w

def Success (X : Setting) (a : IntRegs) (v : MachineView) (target p q balance low sp : U64)
    (m : Nat) (args : Words) (y : UInt64) (b : IntRegs) (w : MachineView) : Prop :=
  b.rip = target ∧ b.gpr.get .rsp = a.gpr.get .rsp + 8 ∧
    b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
    b.gpr.get .rax = 0 ∧ w.kernel = v.kernel ∧ w.trace = v.trace ∧
    Field X w p balance ∧ Retains a b ∧ CallerMemory X low sp p q v w ∧
    ∀ i, i < m → ∀ access : AccessKind, access = .read ∨ access = .write →
      PointsTo w.kernel.space X.footprint w.mem access
      (q.toNat + 8*i) (Bits.toBytes (put args 0 y i).toBitVec)

theorem invokeBody {fn : Wasm.Function} {extra used : Nat} {low : U64} {tmp : Words}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge steps : Nat}
    {sp base p q balance : U64} {caller args scratch us : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : Checks k) (params : k ≤ m) (space : 0 < m) (room : k < n)
    (temps : Cells X (start+38) (window k body) low used tmp v)
    (adjacent : low.toNat + 8*used = base.toNat)
    (below : stop start k body + 21 ≤ low.toNat)
    (fieldSep : p.toNat + 8 ≤ low.toNat ∨ base.toNat + 8*n ≤ p.toNat)
    (vectorSep : q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (interval : BodyInterval n used (placed scratch args k) us body steps) :
    Reaches X (Success X a v (caller 2).toBitVec p q balance low sp m args (us k))
      (4 + steps + 2*k + 14) a v := by
  have len : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have bound := l.codeField
  have high := l.codeVector
  have fit := l.codeFrame
  have stack := l.stack
  have sep := l.vectorStack
  have fieldVec := l.vectorField
  have fieldSp := l.fieldFrame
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
  have available := Outside.entryCells (p := p) (a := a) (balance := balance) (charge := charge)
    temps l.entry.cells.room (by omega) (by omega) (by omega) (by omega)
  refine (runBody checks params space room vector atCopy available adjacent (by omega)
    src resultPtr endLow interval).mono ?_
  rintro c u ⟨next, zero, top, ctx, quiet, data, t, localMem, resultMem⟩
  have after := localMem.field paid (by omega)
  have balanceAt := resultMem.field after (by omega)
  have atTail : Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3
      (saved a caller) (activeView v a sp p balance charge) :=
    ⟨savedCells.apart, by omega, savedCells.aligned, savedCells.room, exitCode, savedCells.data⟩
  have intact := localMem.cells atTail (by omega) (.inr (by omega))
  refine ⟨⟨zero, resultMem.kernel.trans localMem.kernel, resultMem.trace.trans localMem.trace,
    (Retains.allocate regs).trans quiet, CallerMemory.call l.frame.apart l.entry.cells.room
      (by omega) localMem resultMem, data⟩,
    next, ?_, ?_, balanceAt, resultMem.cells intact (by omega) (by omega)⟩
  · rw [top, l.alloc]
  · rw [ctx, dest]

#print axioms invokeBody

theorem invoke {fn : Wasm.Function} {extra : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge steps : Nat}
    {sp base p q balance : U64} {caller args scratch us : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : Checks k) (params : k ≤ m) (space : 0 < m) (room : k < n)
    (interval : Interval n (placed scratch args k) us body steps) :
    Reaches X (Success X a v (caller 2).toBitVec p q balance base sp m args (us k))
      (4 + steps + 2*k + 14) a v := by
  exact invokeBody h policy enough l checks params space room l.frame.empty
    (by simp) l.codeFrame l.fieldFrame.symm l.vectorStack interval.body

#print axioms invoke

end LeanExe.X86.Copy
