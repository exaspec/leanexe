module

public import DirectX86.DispatchCase

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Wasm Verified.Wasi Verified.Wasi.OracleHost LeanExe.Wasi

variable (sys : System) (st : Store Guest)

theorem readStep :
    readInvoke sys.oracle st (packet 0 0 1 8) =
      if allowed 0 st.mem then
        ioResult st (sys.answer st.host.world.log (.read (amount st.mem).toUInt64))
      else .Trap st "host: fd_read memory range is invalid" := by
  have test : (16 ≤ st.mem.pages * 65536 ∧
      (pointer st.mem).toNat + (amount st.mem).toNat ≤ st.mem.pages*65536 ∧
      (pointer st.mem).toNat + (amount st.mem).toNat ≤ 2^32 ∧
      (amount st.mem = 0 ∨ 16 ≤ (pointer st.mem).toNat)) ↔ allowed 0 st.mem := by
    simp only [allowed, inMemory, safeRead, pointer, amount, ne_eq, not_true_eq_false,
      false_or, and_assoc]
  simp only [packet, readInvoke, ← test, pointer, amount]
  split
  · have list (bs) : (bytesOfList bs).data.data.toList = bs := by simp [bytesOfList]
    simp only [System.oracle, readData, list, Transfer.committed, readAfter,
      Answer.err32, Answer.read_count]
    rfl
  · rfl

theorem writeStep (out : Output) :
    writeOutput sys.oracle st out =
      if allowed 1 st.mem then
        ioResult st (sys.answer st.host.world.log (.write out (offered st.mem)))
      else .Trap st "host: fd_write memory range is invalid" := by
  have test : allowed 1 st.mem ↔ inMemory st.mem :=
    ⟨And.left, fun h => ⟨h, .inl (by decide)⟩⟩
  simp only [writeOutput, test, inMemory]
  split
  · simp only [System.oracle, Transfer.committed, writeAfter, Answer.err32, Answer.write_count]
    rfl
  · rfl

theorem readCase (fd x y z : UInt32) :
    RequestCase sys st 0 (packet fd x y z) (readInvoke sys.oracle st (packet fd x y z)) := by
  by_cases good : validIO 0 fd x y z
  · obtain ⟨desc, rfl, rfl, rfl⟩ := good
    change fd = 0 at desc
    subst fd
    rw [readStep]
    split
    · exact .io .read ‹_›
    · exact .bounds (by decide) rfl ‹_› (by decide)
  have invalid : readInvoke sys.oracle st (packet fd x y z) =
      .Trap st "host: fd_read arguments are invalid" := by
    unfold packet readInvoke
    split
    · exfalso
      apply good
      simp_all [validIO, validFd]
    · rfl
  rw [invalid]
  exact .invalid (by decide) good (by decide)

theorem writeCase (fd x y z : UInt32) :
    RequestCase sys st 1 (packet fd x y z) (writeInvoke sys.oracle st (packet fd x y z)) := by
  by_cases good : validIO 1 fd x y z
  · obtain ⟨desc, rfl, rfl, rfl⟩ := good
    change fd = 1 ∨ fd = 2 at desc
    rcases desc with rfl|rfl
    · change RequestCase _ _ _ _ (writeOutput sys.oracle st .stdout)
      rw [writeStep]
      split
      · exact .io (.write .stdout) ‹_›
      · exact .bounds (by decide) (.inl rfl) ‹_› (by decide)
    · change RequestCase _ _ _ _ (writeOutput sys.oracle st .stderr)
      rw [writeStep]
      split
      · exact .io (.write .stderr) ‹_›
      · exact .bounds (by decide) (.inr rfl) ‹_› (by decide)
  have invalid : writeInvoke sys.oracle st (packet fd x y z) =
      .Trap st "host: fd_write arguments are invalid" := by
    unfold packet writeInvoke
    split
    · exfalso
      apply good
      simp_all [validIO, validFd]
    · exfalso
      apply good
      simp_all [validIO, validFd]
    · rfl
  rw [invalid]
  exact .invalid (by decide) good (by decide)

#print axioms readCase
#print axioms writeCase

end LeanExe.X86.StaticSum
