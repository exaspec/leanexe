module

public import DirectX86.CopyWindow
public import DirectX86.BodyInterval

/-! The same argument and result copies around bodies that also use
temporary storage below RSP. Only R12, R13 and RSP must survive the body. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

variable {X : Setting} {sp q base : U64} {n m start steps k extra : Nat} {a : IntRegs}
    {v : MachineView} {args ws us tmp : Words} {body : List UInt8}

theorem runBody (checks : Checks k) (enough : k ≤ m) (space : 0 < m) (room : k < n)
    (src : Cells X start (window k body) q m args v)
    (dst : At X start (window k body) sp n ws 0 a v)
    (scratch : Cells X start (window k body) base extra tmp v)
    (adjacent : base.toNat + 8*extra = sp.toNat)
    (sep : q.toNat + 8*m ≤ base.toNat ∨ sp.toNat + 8*n ≤ q.toNat)
    (ptr : a.gpr.get .rsi = q) (ret : a.gpr.get .r13 = q)
    (low : start + exitOffset k body < 2^47)
    (interval : BodyInterval n extra (placed ws args k) us body steps) :
    Reaches X (fun b w =>
      b.rip = pc start (exitOffset k body) ∧ b.gpr.get .rax = 0 ∧
      b.gpr.get .rsp = sp ∧ b.gpr.get .r12 = a.gpr.get .r12 ∧
      Retains a b ∧ Cells X start (window k body) q m (put args 0 (us k)) w ∧
      ∃ u, Outside X base (extra+n) v u ∧ Outside X q 1 u w) (4 + steps + 2*k) a v := by
  refine (arguments k checks.inputs enough (Nat.le_of_lt room) src dst (by omega) ptr _ rfl).bind ?_
  rintro b w ⟨init, regs, out⟩
  have available := out.cells scratch dst.2.2.before (.inl (Nat.le_of_eq adjacent))
  have middle := interval (X := X) (start := start) (sp := sp) (a := b) (v := w)
    (low := base) (tmp := tmp) ((argumentsBytes k).map UInt8.toBitVec)
    ((normalBytes k).map UInt8.toBitVec)
  simp only [List.length_map, argLength] at middle
  refine (middle init available adjacent).bind ?_
  rintro c u ⟨⟨rip, rsp, cells⟩, ctx, outPtr, quiet, keep⟩
  have untouched := (out.widen (low := base) (m := extra+n) (by omega) (by omega)).trans keep
  have vector := untouched.cells src scratch.before (by omega)
  have ptr' := outPtr.trans ((regs .r13 (by decide) (by decide)).trans ret)
  let pre := (argumentsBytes k).map UInt8.toBitVec ++ body.map UInt8.toBitVec
  have len : pre.length = 15*k + body.length := by simp [pre, argLength]
  refine (result checks.output room space cells vector ptr' rsp pre []
    (by simp [pre]) (by rw [len]; exact rip) (by rw [len]; exact low)).mono ?_
  rintro d z ⟨next, after, _, data, outside⟩
  rw [len] at next
  refine ⟨next, by simp [after, Table.get_set], ?_, ?_, ?_, data, u, untouched, outside⟩
  · simp [after, Table.get_set, rsp]
  · simp [after, Table.get_set, ctx, regs .r12 (by decide) (by decide)]
  · refine (regs.retains.trans quiet).trans ?_
    rintro g (rfl | rfl | rfl | rfl) <;> simp [after, Table.get_set]

#print axioms runBody

end LeanExe.X86.Copy
