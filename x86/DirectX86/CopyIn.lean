module

public import DirectX86.CopyOps

/-! From an argument vector to a freshly reserved stack frame.
No assumption on the uninitialized contents of the destination. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

theorem Outside.cells {X : Setting} {sp q : U64} {n m start : Nat} {v w : MachineView}
    {code : List Byte} {ws : Words}
    (h : Outside X sp n v w) (old : Cells X start code q m ws v)
    (text : start + code.length ≤ sp.toNat)
    (sep : q.toNat + 8*m ≤ sp.toNat ∨ sp.toNat + 8*n ≤ q.toNat) :
    Cells X start code q m ws w := by
  refine ⟨by rw [h.kernel]; exact old.apart, old.before, old.aligned, old.room,
    h.keep old.text (.inl text), ?_⟩
  intro i lt k access
  refine h.keep (old.data i lt k access) ?_
  change (addr q i).toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ (addr q i).toNat
  rw [old.address lt]
  omega

end LeanExe.X86.Slot

namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def placed (ws args : Words) (count : Nat) : Words :=
  fun i => if i < count then args i else ws i

variable {X : Setting} {sp q : U64} {n m start i : Nat} {a : IntRegs} {v : MachineView}
    {args ws : Words} {code : List Byte}

theorem placed_step :
    put (placed ws args i) i (args i) = placed ws args (i+1) := by
  funext j
  unfold put placed
  by_cases eq : j = i
  · simp [eq]
  · simp only [ite_eq_right eq, show j < i+1 ↔ j < i by omega]

def argOK (code : List Byte) (off i : Nat) :=
  matchesOp code off 7 (readArg (disp i)) && matchesOp code (off+7) 8 (store (disp i))

theorem takeArg {off : Nat} (arg : i < m) (slot : i < n)
    (src : Cells X start code q m args v)
    (dst : At X start code sp n ws off a v)
    (ptr : a.gpr.get .rsi = q) (ok : argOK code off i = true) :
    Reaches X (fun b w =>
      At X start code sp n (put ws i (args i)) (off+15) b w ∧
      Keeps a b ∧ b.flags.df = a.flags.df ∧ Outside X sp n v w) 2 a v := by
  obtain ⟨rip, rsp, cells⟩ := dst
  simp only [argOK, Bool.and_eq_true] at ok
  obtain ⟨get, set⟩ := ok
  obtain ⟨inAlign, inLow⟩ := src.limits arg
  obtain ⟨outAlign, outLow⟩ := cells.limits slot
  refine Slot.step cells.text cells.low get rip fun _ _ _ plain restarts =>
    read (value := (args i).toBitVec) plain restarts (by rw [ptr]; rfl)
      inAlign inLow (src.data i arg _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low set rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts (by simp [IntRegs.set, Table.get_set, rsp, addr])
      outAlign outLow (cells.data i slot _ (.inr rfl)) ?_
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, rfl, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.update slot (args i)
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.outside slot (args i)

theorem one (valid : checkArg i = true) (arg : i < m) (slot : i < n)
    (src : Cells X start code q m args v)
    (dst : At X start code sp n ws (15*i) a v)
    (ptr : a.gpr.get .rsi = q)
    (pre post : List Byte) (offset : pre.length = 15*i)
    (shape : code = pre ++ ((argumentBytes i).map UInt8.toBitVec ++ post)) :
    Reaches X (fun b w =>
      At X start code sp n (put ws i (args i)) (15*(i+1)) b w ∧
      Keeps a b ∧ Outside X sp n v w) 2 a v := by
  simp only [checkArg, Bool.and_eq_true] at valid
  have get := matches_inside valid.1 pre post
  have set := matches_inside valid.2 pre post
  rw [← shape, offset] at get set
  rw [Nat.mul_add, Nat.mul_one]
  exact (takeArg arg slot src dst ptr (Bool.and_eq_true_iff.mpr ⟨get, set⟩)).mono
    fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩

theorem argLength (k : Nat) : (argumentsBytes k).length = 15*k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [argumentsBytes, List.length_append, ih, Nat.mul_add, Nat.mul_one]
    rfl

#print axioms one

theorem arguments (k : Nat) (ok : (List.range k).all checkArg = true)
    (enough : k ≤ m) (room : k ≤ n)
    (src : Cells X start code q m args v)
    (dst : At X start code sp n ws 0 a v)
    (sep : q.toNat + 8*m ≤ sp.toNat ∨ sp.toNat + 8*n ≤ q.toNat)
    (ptr : a.gpr.get .rsi = q)
    (rest : List Byte) (shape : code = (argumentsBytes k).map UInt8.toBitVec ++ rest) :
    Reaches X (fun b w =>
      At X start code sp n (placed ws args k) (15*k) b w ∧
      Keeps a b ∧ Outside X sp n v w) (2*k) a v := by
  induction k generalizing rest with
  | zero =>
    rw [Nat.mul_zero, Reaches]
    rw [show placed ws args 0 = ws by funext j; simp [placed]]
    exact ⟨dst, fun _ _ _ => rfl, .refl⟩
  | succ i ih =>
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at ok
    rw [argumentsBytes, List.map_append, List.append_assoc] at shape
    have before := ih ok.1 (by omega) (by omega) _ shape
    rw [show 2*(i+1) = 2 + 2*i by omega]
    refine before.bind ?_
    rintro b w ⟨next, regs, untouched⟩
    have vcopy := untouched.cells src dst.2.2.before sep
    have ptr' : b.gpr.get .rsi = q := (regs .rsi (by decide) (by decide)).trans ptr
    refine (one ok.2 (by omega) (by omega) vcopy next ptr' _ _
      (by rw [List.length_map, argLength]) shape).mono ?_
    rintro c u ⟨last, more, keep⟩
    have result : put (placed ws args i) i (args i) = placed ws args (i+1) := by
      funext j
      by_cases eq : j = i
      · simp [put, placed, eq]
      · simp [put, placed, eq, show j < i + 1 ↔ j < i by omega]
    rw [result] at last
    exact ⟨last, regs.trans more, untouched.trans keep⟩

#print axioms arguments

end LeanExe.X86.Copy
