module

public import DirectX86.ControlWindow
public import DirectX86.Subframe

/-! Extract an in-frame call window. The CALL offset and status jump
are both relative to the start of the module, even when the containing
function and the target are at nonzero offsets. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def siteBytes (text : List Byte) (off : Nat) := (text.drop off).take 24

def siteOK (text : List Byte) (start off target slot exit : Nat) : Bool :=
  let code := siteBytes text off
  off + 24 ≤ text.length &&
    checkSite (code.take 16) (start+off) target slot &&
    statusOK (code.drop 16) (rel64 (start+off+24) exit)

variable {text : List Byte} {start off target slot exit base n : Nat}
  {X : Setting} {a : IntRegs} {v : MachineView} {ws : Words} {sp : U64}

theorem siteWindow (ok : siteOK text start off target slot exit = true)
    (atPC : At X (base+start) text sp n ws off a v) (fits : base+exit < 2^47) :
    off+24 ≤ text.length ∧ Window X a v (siteBytes text off) base (start+off) target slot
      (rel64 (start+off+24) exit) := by
  simp only [siteOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨bound, prefixOK⟩, suffixOK⟩ := ok
  obtain ⟨rip, _, cells⟩ := atPC
  refine ⟨bound, prefixOK, suffixOK, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [siteBytes, List.length_take, List.length_drop]; omega
  · simpa only [pc, Nat.add_assoc, Nat.add_zero] using rip
  · have := cells.low
    omega
  · rw [show pc (base+(start+off)+16) 8 = pc base (start+off+24) by
        simp only [pc, Nat.add_assoc], relative]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) fits
  · rw [← Nat.add_assoc]
    exact (cells.text.drop off).take 24

theorem returnPC (base start off : Nat) :
    pc (base+(start+off)) 24 = pc (base+start) (off+24) := by
  simp only [pc, Nat.add_assoc]

#print axioms siteWindow
#print axioms returnPC

end LeanExe.X86.Native.Control
