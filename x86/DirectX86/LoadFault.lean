module

public import DirectX86.LoadGuard

/-! The bounds handler sets status 2 and skips the division handler. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def failure : List UInt8 := [0xb8,2,0,0,0,0xe9,10,0,0,0]

theorem jump10 {s : WpEnv} {r : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (low : (r.rip + 10).toNat < 2^47)
    (k : Q { r with rip := r.rip + 10 } x.mem) :
    s.Computes (.branch (.jmp .b64 10)) r x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .jump (target := r.rip + 10) o low ⟨rfl, _, rfl, k⟩

theorem handle {X : Setting} {r : IntRegs} {v : MachineView} {start : Nat}
    (pre post : List Byte)
    (code : PointsTo v.kernel.space X.footprint v.mem .execute start
      (pre ++ (failure.map UInt8.toBitVec ++ post)))
    (low : start + pre.length + 20 < 2^47)
    (room : start + (pre ++ (failure.map UInt8.toBitVec ++ post)).length < 2^47)
    (rip : r.rip = pc start pre.length) :
    Reaches X (fun b w => w = v ∧ b = {(r.set .rax 2) with rip := pc start (pre.length+20)})
      2 r v := by
  have status : matchesOp (failure.map UInt8.toBitVec) 0 5 (imm .rax 2) = true := by decide +kernel
  have jump : matchesOp (failure.map UInt8.toBitVec) 5 5 (.branch (.jmp .b64 10)) = true := by
    decide +kernel
  have dest : pc start (pre.length+10) + 10 = pc start (pre.length+20) :=
    (BitVec.ofNat_add ..).symm
  have destLow : (pc start (pre.length+10) + 10).toNat < 2^47 := by
    rw [dest]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step code room (matches_inside status pre post) rip fun _ _ _ _ _ => setImm ?_
  refine Slot.step code room (matches_inside jump pre post) rfl fun _ _ _ _ _ => jump10 destLow ?_
  rw [Reaches]
  exact ⟨rfl, by rw [show pc start (pre.length+5+5) + 10 = _ from dest]; rfl⟩

#print axioms handle

end LeanExe.X86.Bounds
