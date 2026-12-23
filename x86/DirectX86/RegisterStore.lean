module

public import DirectX86.RegisterLoads
public import DirectX86.RegisterRun
public import DirectX86.CopyIn

/-! Execute the compiler's long-displacement result store at the
end of a register expression. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

variable {bytes : List Byte} {i start n k : Nat} {a : IntRegs} {v : MachineView}
    {sp : U64} {ws : Words} {X : Setting}

theorem outputOp (small : k ≤ 3) :
    matchesOp ((outputBytes k).map UInt8.toBitVec) 0 8 (store (disp k)) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

theorem writeResult (room : k < n)
    (enc : matchesOp bytes i 8 (store (disp k)) = true)
    (cells : Cells X start bytes sp n ws v)
    (rip : a.rip = pc start i) (rsp : a.gpr.get .rsp = sp)
    {y : UInt64} (value : a.gpr.get .rax = y.toBitVec) :
    Reaches X (fun b w =>
      At X start bytes sp n (put ws k y) (i+8) b w ∧ b.gpr = a.gpr ∧
        b.flags.df = a.flags.df ∧ Outside X sp n v w) 1 a v := by
  obtain ⟨align, low⟩ := cells.limits room
  have old := cells.data k room .write (.inr rfl)
  refine Slot.step cells.text cells.low enc rip fun _ _ _ plain restarts =>
    storeWord (value := (ws k).toBitVec) plain restarts (by rw [rsp]; rfl) align low old ?_
  rw [Reaches]
  refine ⟨⟨rfl, rsp, ?_⟩, rfl, rfl, ?_⟩
  · simpa only [updated, value] using cells.update room y
  · simpa only [updated, value] using cells.outside room y

theorem bodySpan (t : Tree k) (small : k ≤ 3) (pre post : List Byte) :
    let code := pre ++ ((body t).map UInt8.toBitVec ++ post)
    ∃ j, Span code pre.length j (inputsCode k ++ t.code) ∧
      matchesOp code j 8 (store (disp k)) = true ∧ j+8 = pre.length + (body t).length := by
  let ops := inputsCode k ++ t.code
  have eq : ((assemble ops).map UInt8.ofBitVec).map UInt8.toBitVec = assemble ops := by
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  have size : (outputBytes k).length = 8 := rfl
  intro code
  simp only [code, body, List.map_append, show (inputsCode k ++ t.code) = ops from rfl, eq,
    List.append_assoc]
  refine ⟨pre.length + (assemble ops).length, ⟨?_, ?_, rfl, _, List.drop_left⟩, ?_, ?_⟩
  · simp [List.length_append]
  · rw [List.all_append, inputsEncoded small, encodes_code, Bool.true_and]
  · simpa only [List.length_append, Nat.add_zero, List.append_assoc] using
      matches_inside (outputOp small) (pre ++ assemble ops) post
  · simp only [List.length_append, List.length_map, size, Nat.add_assoc]

#print axioms writeResult
#print axioms bodySpan

end LeanExe.X86.Register
