module

public import DirectX86.StaticHost
public import Demos.RunningSum.Correct

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Demos.StreamFold LeanExe.Wasi Verified.Wasi

def remaining (input : List UInt8) (log : Log) := input.drop (inputs log).length

def position (input : List UInt8) (rank : Log → Nat) (log : Log) : StreamPosition :=
  ⟨(remaining input log).map UInt8.toUInt64, outputWords log, rank log⟩

def represents (input : List UInt8) (rank : Log → Nat) (p : StreamPosition) (f : Files) :=
  p = position input rank f.log

structure Reliable (sys : System) (input : List UInt8) (rank : Log → Nat) : Prop where
  read : ∀ log,
    let a := sys.answer log (.read 4096)
    a.err = 0 ∧ a.input = (remaining input log).take a.input.length ∧
      (a.input.length = 0 → remaining input log = [])
  write : ∀ log bs, 0 < bs.data.size →
    let a := sys.answer log (.write .stdout bs)
    a.err = 0 ∧ (a.count = 0 → rank (log ++ a.log) < rank log)

variable {sys : System} {input : List UInt8} {rank : Log → Nat}

theorem read_extends (f : Files) (a : Answer (.read 4096))
    (prefixEq : a.input = (remaining input f.log).take a.input.length) :
    remaining input f.log = a.input ++ remaining input (f.extend a).log := by
  have drop : remaining input (f.extend a).log = (remaining input f.log).drop a.input.length := by
    rw [Files.extend, remaining, remaining, inputs_append, List.length_append, taken, raw_length,
      List.drop_drop]
  rw [drop]
  exact (List.take_append_drop a.input.length _).symm.trans
    (congrArg (· ++ (remaining input f.log).drop a.input.length) prefixEq.symm)

theorem Reliable.stream (h : Reliable sys input rank) :
    StreamHost sys.streams (represents input rank) := by
  constructor
  · intro p f _
    let a := sys.answer f.log (.read 4096)
    refine ⟨bytesOfList a.input, f.extend a, ?_⟩
    change (Transfer.returned a.err (bytesOfList a.input), f.extend a) = _
    exact congrArg (fun n => (Transfer.returned n (bytesOfList a.input), f.extend a)) (h.read f.log).1
  · intro p f bs _ hn
    let a := sys.answer f.log (.write .stdout bs)
    refine ⟨a.count, f.extend a, ?_⟩
    exact congrArg (fun n => (Transfer.returned n a.count, f.extend a)) (h.write f.log bs hn).1
  · intro p f r g hp event
    let a := sys.answer f.log (.read 4096)
    change (Transfer.returned a.err (bytesOfList a.input), f.extend a) = (r, g) at event
    cases event
    change p = _ at hp
    subst p
    obtain ⟨(ok : a.err = 0), same, eof⟩ := h.read f.log
    refine ⟨bytesOfList a.input, _, congrArg (fun n => Transfer.returned n (bytesOfList a.input)) ok,
      rfl, ?_, ?_, ?_⟩
    · change (remaining input f.log).map UInt8.toUInt64 =
        byteWords (bytesOfList a.input) ++ (remaining input (f.extend a).log).map UInt8.toUInt64
      rw [read_extends f a same]
      simp [byteWords, bytesOfList]
    · intro empty
      rw [bytesOfList_size] at empty
      change (remaining input f.log).map UInt8.toUInt64 = []
      rw [eof empty]
      rfl
    · change outputWords (f.log ++ a.log) = _
      rw [words_append, noOutput, List.append_nil]
      rfl
  · intro p f bs r g hp hn event
    let a := sys.answer f.log (.write .stdout bs)
    change (Transfer.returned a.err a.count, f.extend a) = (r,g) at event
    cases event
    change p = _ at hp
    subst p
    obtain ⟨(ok : a.err = 0), progress⟩ := h.write f.log bs hn
    refine ⟨a.count, _, congrArg (fun n => Transfer.returned n a.count) ok, rfl, ?_, ?_, progress⟩
    · simp only [position, Files.extend, remaining, inputs_append, noInput, List.append_nil]
    · change outputWords (f.log ++ a.log) = outputWords f.log ++ _
      rw [words_append, written, ite_eq_left rfl]

theorem System.exits (sys : System) (input : List UInt8) (rank : Log → Nat) :
    Demos.RunningSum.ExitAccepted sys.streams (represents input rank) := by
  intro _ _ _ _ _ _ _ impossible
  exact impossible.1.elim

#print axioms Reliable.stream
#print axioms System.exits

end LeanExe.X86.StaticSum
