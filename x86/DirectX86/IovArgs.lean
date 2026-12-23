module

public import DirectX86.VectorRead

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd x y z : UInt32}

def compareArg (i : Nat) (expected : UInt32) : Instr :=
  .arithmetic (.cmp .b32 (.mem (Memory.addr (some .r8) (Bits.ofNat 64 (8*i)))
    (.imm expected.toBitVec)))

private theorem testArg {i ip n : Nat} {P : IntRegs → MachineView → Prop}
    (code : HostCode X v) (input : IOArgs s start idx fd a) (rip : a.rip = pc base ip)
    (arg : Arg32 X v s.vector i x) (expected : UInt32)
    (check : Slot.matchesOp hostText ip 5 (compareArg i expected) = true)
    (jump : Slot.matchesOp hostText (ip+5) n (.branch (.jcc .notEqual .b64
      (pc base 0xe3 - pc base (ip+5+n)))) = true)
    (fail : x ≠ expected → ∀ b, b.rip = pc base 0xe3 → IOArgs s start idx fd b → Path X P b v)
    (pass : x = expected → ∀ b, b.rip = pc base (ip+5+n) → IOArgs s start idx fd b →
      Path X P b v) :
    Path X P a v := by
  have decision : Cond.notEqual.holds (compareFlags x.toBitVec expected.toBitVec a.flags) =
      true ↔ x ≠ expected := by
    rw [cmp_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, ← UInt32.toNat_inj]
    rfl
  have eq : Memory.atBase {a with rip := pc base (ip+5)} (some .r8) + Bits.ofNat 64 (8*i) =
      s.vector + Bits.ofNat 64 (8*i) := congrArg (· + Bits.ofNat 64 (8*i)) input.args
  refine code.step (n := 5) rip (fun _ _ _ plain rs =>
    Memory.compare32 (base := some .r8) (d := Bits.ofNat 64 (8*i))
      (p := s.vector + Bits.ofNat 64 (8*i)) (v := x.toBitVec) (imm := expected.toBitVec)
      plain rs eq arg.low arg.align arg.held ?_) check
  refine code.branch (off := ip+5) (n := n) rfl .notEqual 0xe3 jump (by decide) ?_ ?_
  · intro taken
    exact fail (decision.mp taken) _ rfl (input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction) rfl rfl rfl rfl)
  · intro skip
    have ok : x = expected := by
      by_contra no
      exact Bool.noConfusion ((decision.mpr no).symm.trans skip)
    exact pass ok _ rfl (input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction) rfl rfl rfl rfl)

abbrev validIO (idx : Nat) (fd x y z : UInt32) := validFd idx fd ∧ x = 0 ∧ y = 1 ∧ z = 8

theorem checkIO (code : HostCode X v) (input : Head s start idx fd a) (limit : idx ≤ 1)
    (iov : Arg32 X v s.vector 1 x) (count : Arg32 X v s.vector 2 y)
    (result : Arg32 X v s.vector 3 z) :
    Path X (atIO s start v idx fd (if validIO idx fd x y z then 0x6a else 0xe3)) a v := by
  refine (checkFD code input limit).bind ?_
  rintro b _ ⟨rfl, rip, kept⟩
  by_cases desc : validFd idx fd
  · rw [ite_eq_left desc] at rip
    refine testArg (n := 6) code kept rip iov 0 (by decide +kernel) (by decide +kernel) ?_ ?_
    · intro no b eq h
      rw [ite_eq_right (show ¬validIO idx fd x y z from fun ok => no ok.2.1)]
      exact .done ⟨rfl, eq, h⟩
    intro good b at₂ regs
    refine testArg (n := 6) code regs at₂ count 1 (by decide +kernel) (by decide +kernel) ?_ ?_
    · intro no b eq h
      rw [ite_eq_right (show ¬validIO idx fd x y z from fun ok => no ok.2.2.1)]
      exact .done ⟨rfl, eq, h⟩
    intro one b at₃ regs
    refine testArg (n := 2) code regs at₃ result 8 (by decide +kernel) (by decide +kernel) ?_ ?_
    · intro no b eq h
      rw [ite_eq_right (show ¬validIO idx fd x y z from fun ok => no ok.2.2.2)]
      exact .done ⟨rfl, eq, h⟩
    intro eight b eq h
    rw [ite_eq_left (show validIO idx fd x y z from ⟨desc, good, one, eight⟩)]
    exact .done ⟨rfl, eq, h⟩
  · rw [ite_eq_right desc] at rip
    rw [ite_eq_right (show ¬validIO idx fd x y z from fun ok => desc ok.1)]
    exact .done ⟨rfl, rip, kept⟩

#print axioms checkIO

end LeanExe.X86.StaticSum
