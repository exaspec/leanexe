module

public import DirectX86.CopyIn

/-! Normal single-result path. The short copy, status and rel32 jump
occupy 19 bytes. The jump skips two 10-byte trap handlers. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def normalBytes (i : Nat) : List UInt8 :=
  resultBytes i ++ [0x31,0xc0,0xe9,20,0,0,0]

def checkResult (i : Nat) : Bool :=
  matchesOp ((normalBytes i).map UInt8.toBitVec) 0 8 (load .rax (disp i))

theorem resultOps (i : Nat) :
    let out := (normalBytes i).map UInt8.toBitVec
    matchesOp out 8 4 writeResult = true ∧
    matchesOp out 12 2 clear = true ∧
    matchesOp out 14 5 jumpExit = true := by
  exact (by decide +kernel :
    let out := (normalBytes 0).map UInt8.toBitVec
    matchesOp out 8 4 writeResult = true ∧
    matchesOp out 12 2 clear = true ∧
    matchesOp out 14 5 jumpExit = true)

variable {X : Setting} {sp q : U64} {n m start i : Nat} {a : IntRegs} {v : MachineView}
    {args ws : Words} {code : List Byte}

theorem result (valid : checkResult i = true) (slot : i < n) (space : 0 < m)
    (src : Cells X start code sp n ws v)
    (dst : Cells X start code q m args v)
    (ptr : a.gpr.get .r13 = q) (rsp : a.gpr.get .rsp = sp)
    (pre post : List Byte) (shape : code = pre ++ ((normalBytes i).map UInt8.toBitVec ++ post))
    (rip : a.rip = pc start pre.length)
    (low : start + (pre.length + 39) < 2^47) :
    Reaches X (fun b w =>
      b.rip = pc start (pre.length + 39) ∧ b.gpr = a.gpr.set .rax 0 ∧
      w = updated v q 0 (ws i) ∧
      Cells X start code q m (put args 0 (ws i)) w ∧ Outside X q 1 v w) 4 a v := by
  obtain ⟨storeResult, status, jump⟩ := resultOps i
  unfold checkResult at valid
  have get := matches_inside valid pre post
  have set := matches_inside storeResult pre post
  have zero := matches_inside status pre post
  have skip := matches_inside jump pre post
  rw [← shape] at get set zero skip
  obtain ⟨al, lo⟩ := src.limits slot
  have first : addr q 0 = q := by simp [addr, disp, Bits.ofNat]
  have store := dst.data 0 space .write (.inr rfl)
  rw [first] at store
  refine Slot.step src.text src.low get rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl)
      al lo (src.data i slot _ (.inl rfl)) ?_
  refine Slot.step src.text src.low set rfl fun _ _ _ plain restarts =>
    write plain restarts (by simp [IntRegs.set, Table.get_set, ptr]) dst.aligned
      (by have := dst.room; omega) store ?_
  have applied : updated v q 0 (ws i) =
      { v with mem := v.kernel.space.store v.mem q.toNat (Bits.toBytes (ws i).toBitVec) } := by
    rw [updated, first]
  have text := (dst.update space (ws i)).text
  rw [applied] at text
  refine Slot.step text dst.low zero rfl fun _ _ _ _ _ => clearStatus _ _ _ _ fun _ => ?_
  have target : pc start (pre.length + 19) + 20 = pc start (pre.length + 39) :=
    (BitVec.ofNat_add ..).symm
  refine Slot.step text dst.low skip rfl fun _ _ _ _ _ => skipFaults ?_ ?_
  · change (pc start (pre.length + 19) + 20).toNat < 2^47
    rw [target]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) low
  rw [Reaches]
  refine ⟨target, ?_, ?_, ?_, ?_⟩
  · simp [IntRegs.set, Table.set_set]
  · simp [IntRegs.set, Table.get_set, applied]
  · simpa only [applied, IntRegs.set, Table.get_set_self] using dst.update space (ws i)
  · have single : Cells X start code q 1 args v :=
      ⟨dst.apart, dst.before, dst.aligned, by have := dst.room; omega, dst.text,
        fun j hj => dst.data j (by omega)⟩
    simpa only [applied, IntRegs.set, Table.get_set_self] using single.outside (i := 0) (by decide) (ws i)

#print axioms result

end LeanExe.X86.Copy
