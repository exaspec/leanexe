module

public import DirectX86.GuardHeader

/-! The complete native loop test, from the first local read. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def Tests (n : Nat) (ws : Words) (bytes : List UInt8) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    let x := ge (ws 9) (ws 6)
    1186 ≤ post.length →
    At X start code sp n ws pre.length r v →
    Reaches X (fun b w => At X start code sp n (compared (args ws) 13)
      (if x = 0 then pre.length+86 else pre.length+1272) b w ∧
      Keeps r b ∧ Outside X sp n v w) (if x = 0 then 13 else 14) r v

theorem test_header {n : Nat} (ws : Words) (room : 15 ≤ n) : Tests n ws headBytes := by
  have dec : Decides n (args ws) 13 1186 dispatch :=
    decides (by omega) rfl (by decide +kernel)
  intro X start sp r v pre post code x fits init
  simp only [code, headBytes, List.map_append, List.append_assoc] at init ⊢
  have steps : (if x = 0 then 13 else 14 : Nat) = cost x + 6 + 4 := by
    unfold cost
    split <;> rfl
  rw [steps]
  refine (getBoth ws room X start sp r v pre (dispatch.map UInt8.toBitVec ++ post) init).bind ?_
  rintro b u ⟨atB, regs, out⟩
  have go := dec X start sp b u (pre ++ inputs.map UInt8.toBitVec) post fits
  simp only [List.append_assoc, List.length_append, List.length_map, show inputs.length = 32 from rfl] at go atB
  refine (go atB).mono ?_
  rintro d t ⟨atD, keep, outside⟩
  exact ⟨atD, regs.trans keep, out.trans outside⟩

def backBytes : List UInt8 := [0xe9,8,0xfb,0xff,0xff]

theorem jump_patch :
    Native.put32 [0xe9,0,0,0,0].toByteArray 1 (2^32 - 1272) = backBytes.toByteArray := by
  unfold Native.put32
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

theorem advance {n : Nat} {ws us : Words} {bytes : List UInt8}
    (h : Interval n ws us bytes 10) (len : bytes.length = 77) :
    ReturnsTo n ws us (bytes ++ backBytes) 11 1190 := by
  apply h.jump
  rw [len]
  decide +kernel

#print axioms test_header
#print axioms jump_patch
#print axioms advance

end LeanExe.X86.Loop
