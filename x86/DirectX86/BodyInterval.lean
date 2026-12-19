module

public import DirectX86.Interval
public import DirectX86.CallerState

/-! A result-producing interval may use temporary space below RSP.
It preserves the registers holding the instance and vector pointers. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

theorem Outside.widen {X : Setting} {base low : U64} {n m : Nat} {v w : MachineView}
    (h : Outside X base n v w) (before : low.toNat ≤ base.toNat)
    (after : base.toNat + 8*n ≤ low.toNat + 8*m) : Outside X low m v w := by
  refine ⟨h.kernel, h.trace, fun held separate => h.keep held ?_⟩
  omega

theorem Cells.empty {X : Setting} {sp : U64} {start n : Nat} {code : List Byte}
    {ws : Words} {v : MachineView} (cells : Cells X start code sp n ws v) :
    Cells X start code sp 0 ws v :=
  ⟨cells.apart, cells.before, cells.aligned, by have := cells.room; omega, cells.text,
    fun _ lt => False.elim (by omega)⟩

def BodyInterval (n extra : Nat) (ws us : Words) (code : List UInt8) (steps : Nat) : Prop :=
  ∀ {X : Setting} {start : Nat} {sp low : U64} {a : IntRegs} {v : MachineView} {tmp : Words}
    (pre post : List Byte),
    let text := pre ++ (code.map UInt8.toBitVec ++ post)
    At X start text sp n ws pre.length a v →
    Cells X start text low extra tmp v → low.toNat + 8*extra = sp.toNat →
    Reaches X (fun b w => At X start text sp n us (pre.length + code.length) b w ∧
      b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
      Retains a b ∧ Outside X low (extra+n) v w) steps a v

theorem Interval.body {n steps : Nat} {ws us : Words} {code : List UInt8}
    (h : Interval n ws us code steps) : BodyInterval n 0 ws us code steps := by
  intro X start sp low a v tmp pre post text atOp _ same
  refine (h X start sp a v pre post atOp).mono ?_
  rintro b w ⟨result, kept, out⟩
  exact ⟨result, kept .r12 (by decide) (by decide), kept .r13 (by decide) (by decide),
    kept.retains, out.widen (by omega) (by omega)⟩

#print axioms Interval.body

end LeanExe.X86.Slot
