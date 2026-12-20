module

public import DirectX86.CopyOut

/-! A verified stack interval with the compiler's argument loads and
normal single-result path. All assembled bytes are fetched in place. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def window (k : Nat) (body : List UInt8) (resultSlot : Nat := k) : List Byte :=
  (argumentsBytes k).map UInt8.toBitVec ++
    (body.map UInt8.toBitVec ++ (normalBytes resultSlot).map UInt8.toBitVec)

def exitOffset (k : Nat) (body : List UInt8) : Nat := 15*k + body.length + 39

structure Checks (k : Nat) (resultSlot : Nat := k) : Prop where
  inputs : (List.range k).all checkArg = true
  output : checkResult resultSlot = true

variable {X : Setting} {sp q : U64} {n m start steps k : Nat} {a : IntRegs} {v : MachineView}
    {args ws us : Words} {body : List UInt8}

theorem run (checks : Checks k) (enough : k ≤ m) (space : 0 < m) (room : k < n)
    (src : Cells X start (window k body) q m args v)
    (dst : At X start (window k body) sp n ws 0 a v)
    (sep : q.toNat + 8*m ≤ sp.toNat ∨ sp.toNat + 8*n ≤ q.toNat)
    (ptr : a.gpr.get .rsi = q) (ret : a.gpr.get .r13 = q)
    (low : start + exitOffset k body < 2^47)
    (interval : Interval n (placed ws args k) us body steps) :
    Reaches X (fun b w =>
      b.rip = pc start (exitOffset k body) ∧ b.gpr.get .rax = 0 ∧
      Keeps a b ∧ Cells X start (window k body) q m (put args 0 (us k)) w ∧
      ∃ u, Outside X sp n v u ∧ Outside X q 1 u w) (4 + steps + 2*k) a v := by
  refine (arguments k checks.inputs enough (Nat.le_of_lt room) src dst sep ptr _ rfl).bind ?_
  rintro b w ⟨init, regs, out⟩
  have middle := interval X start sp b w ((argumentsBytes k).map UInt8.toBitVec)
    ((normalBytes k).map UInt8.toBitVec)
  simp only [List.length_map, argLength] at middle
  refine (middle init).bind ?_
  rintro c u ⟨⟨rip, rsp, cells⟩, more, keep⟩
  have untouched := out.trans keep
  have vector := untouched.cells src dst.2.2.before sep
  have stable := regs.trans more
  have ptr' := (stable .r13 (by decide) (by decide)).trans ret
  let pre := (argumentsBytes k).map UInt8.toBitVec ++ body.map UInt8.toBitVec
  have len : pre.length = 15*k + body.length := by simp [pre, argLength]
  refine (result checks.output room space cells vector ptr' rsp pre []
    (by simp [pre]) (by rw [len]; exact rip) (by rw [len]; exact low)).mono ?_
  rintro d z ⟨next, after, _, data, outside⟩
  rw [len] at next
  refine ⟨next, by simp [after, Table.get_set], ?_, data, u, untouched, outside⟩
  intro g ne nc
  simp [after, Table.get_set, ne, stable g ne nc]

#print axioms run

end LeanExe.X86.Copy
