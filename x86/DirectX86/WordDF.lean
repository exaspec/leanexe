module

public import DirectX86.FrameAdjust
public import DirectX86.FillSlot

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Slot
open Dispatch Native

theorem undefineDF {s : WpEnv} {r : Regs} {x : InstrState} {u n operands flags Q}
    (k : ∀ f : Flags, f.df = r.flags.df → Q () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands flags) r x Q := by
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons flag _ ih =>
      apply ih (r := { r with flags := r.flags.set (own.get flag) flag })
      intro f df
      apply k
      exact df.trans (by cases flag <;> rfl)
  · show s.Runs (Sem.forM _ flags) r x Q
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons flag _ ih =>
      refine ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) ?_⟩
      intro f df
      apply k
      exact df.trans (by cases flag <;> rfl)

theorem mulDF : SetsKeepingDF (BinOp.mul.instr .rax .rcx) .rax
    (fun t => t.get .rax * t.get .rcx) := by
  rintro _ _ _ _ k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (undefineDF fun _ df => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _ df⟩

theorem binaryDF (op : BinOp) : SetsKeepingDF (op.instr .rax .rcx) .rax
    (fun g => (op.eval (.ofBitVec (g.get .rax)) (.ofBitVec (g.get .rcx))).toBitVec) := by
  cases op
  case mul => exact mulDF
  all_goals rintro _ _ _ _ k r _ rfl
  case add | sub =>
    refine ⟨rfl, _, rfl, k _ ?_⟩
    rfl
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, k _ ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩
      rfl

def pairOK (code : List Byte) (off i len : Nat) (op : BinOp) :=
  matchesOp code off 8 (load .rax (disp i)) &&
  matchesOp code (off+8) 8 (load .rcx (disp (i+1))) &&
  matchesOp code (off+16) len (op.instr .rax .rcx) &&
  matchesOp code (off+16+len) 8 (store (disp i))

theorem pairDF {X : Setting} {a : IntRegs} {v : MachineView} {start n off i len : Nat}
    {code : List Byte} {sp : U64} {ws : Words} {op : BinOp}
    (atPC : At X start code sp n ws off a v) (room : i+1 < n)
    (ok : pairOK code off i len op = true) :
    Reaches X (fun b w => At X start code sp n (put ws i (result op (ws i) (ws (i+1))))
      (off+16+len+8) b w ∧ Keeps a b ∧ b.flags.df = a.flags.df ∧ Outside X sp n v w) 4 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  have lhs : i < n := by omega
  obtain ⟨al, lo⟩ := cells.limits lhs
  obtain ⟨ar, lr⟩ := cells.limits room
  simp only [pairOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨left, right⟩, alu⟩, save⟩ := ok
  refine step cells.text cells.low left rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al lo
      (cells.data i lhs _ (.inl rfl)) ?_
  refine step cells.text cells.low right rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws (i+1)).toBitVec) plain restarts ?_ ar lr
      (cells.data _ room _ (.inl rfl)) ?_
  · simp [IntRegs.set, Table.get_set, rsp, addr]
  refine step cells.text cells.low alu rfl fun _ _ _ _ _ => binaryDF op _ _ _ _ fun _ df => ?_
  refine step cells.text cells.low save rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ al lo
      (cells.data _ lhs _ (.inr rfl)) ?_
  · simp [IntRegs.set, Table.get_set, rsp, addr]
  rw [Reaches]
  let y := result op (ws i) (ws (i+1))
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, df, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simp only [IntRegs.set, Table.get_set]
    exact cells.update lhs y
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · simp only [IntRegs.set, Table.get_set]
    exact cells.outside lhs y

#print axioms binaryDF
#print axioms pairDF

end LeanExe.X86.Slot
