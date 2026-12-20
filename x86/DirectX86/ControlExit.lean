module

public import DirectX86.ControlCarry

/-! Validate an explicit control transfer. The result goes to the
first operand slot. The source skips the suffix, and the installed jump
must land at the target selected by the source label stack. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {lim : Depth}
    {pos entry arity k n off mid h depth : Nat} {body : List UInt8}
    {p q x : Program} {op : Instruction}

def jumpTo (labels : List Nat) (endPC : Nat) : Instruction → Nat
  | .br i => labels[i]?.getD endPC
  | _ => endPC

theorem Safe.exit (first : Safe m k (h+1) p lim) (transfer : op = .ret ∨ ∃ i, i ≤ depth ∧ op = .br i) :
    Settles m k depth (p ++ op :: q) lim := by
  intro α host st fuel ws bound ends
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel := by
    intro eq
    rw [eq] at ends
    exact ends rfl
  obtain ⟨us, eq⟩ := first bound ok
  simp only [eq] at ends ⊢
  cases fuel with
  | zero => simp [exec, execOne.eq_def] at ends
  | succ fuel =>
    refine ⟨carryResult us k h, ?_⟩
    rcases transfer with rfl | ⟨i, valid, rfl⟩ <;> rw [exec, execOne.eq_def]
    · exact carry_ret
    · exact carry_break valid

theorem Motion.exit {labels : List Nat} (first : Motion m im e pos entry arity k n body off mid (h+1) p x lim)
    (transfer : op = .ret ∨ ∃ i, i ≤ labels.length ∧ op = .br i)
    (checked : checkCarry (Copy.window arity body k) k n mid h = true)
    (target : jmpOK (Copy.window arity body k) (carryPC mid h) (jumpTo labels (15*arity+body.length) op) = true) :
    Delivers m im e pos entry arity k n body off (carryPC mid h+5) labels (p ++ op :: q) x lim := by
  intro α host st fuel L b w ws limit ct av start
  refine first.then_run limit ct av start ?_
  intro us c z atC
  cases fuel with
  | zero => simp [Follows, exec, execOne.eq_def]
  | succ fuel =>
    intro _
    refine (Active.carry atC ct.1 checked).bind ?_
    intro d u ready
    refine .more (jump ready.here target) ?_
    rintro r j ⟨land, regs, rfl⟩
    have after := move ct ready ⟨land, fun _ _ _ => by rw [regs], .refl⟩
    rcases transfer with rfl | ⟨i, valid, rfl⟩ <;> rw [exec, execOne.eq_def]
    · exact .done ⟨carryResult us k h, carry_ret, after⟩
    · exact .done ⟨carryResult us k h, carry_break valid, after⟩

#print axioms Safe.exit
#print axioms Motion.exit

end LeanExe.X86.Native.Control
