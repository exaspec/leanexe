module

public import DirectX86.Transfer

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open LeanExe.Wasi Demos.StreamFold

def wordOfByte (b : Byte) := (UInt8.ofBitVec b).toUInt64

def outputWords (log : Log) := (Linux.output 1 log).map wordOfByte

def got (e : X86.User.Event Linux.interface) : List Byte :=
  match e with
  | .reply _ (.syscall .read _ _) ans => ans.outputs.headD []
  | _ => []

def inputs (log : Log) := log.flatMap got

@[simp] theorem words_append (a b : Log) : outputWords (a ++ b) = outputWords a ++ outputWords b := by
  simp only [outputWords, Linux.output, List.flatMap_append, List.map_append]

@[simp] theorem inputs_append (a b : Log) : inputs (a ++ b) = inputs a ++ inputs b :=
  List.flatMap_append

variable {op : Operation} {cap : UInt64} {out : Output} {bytes : LeanExe.Bytes}

theorem output_interrupted (op : Operation) : outputWords op.interrupted = [] := by
  cases op with
  | read => rfl
  | write d _ => cases d <;> rfl

theorem inputs_interrupted (op : Operation) : inputs op.interrupted = [] := by
  cases op <;> rfl

theorem noInput (ans : Answer (.write out bytes)) : inputs ans.log = [] := by
  unfold Answer.log
  induction ans.retries with
  | zero => rfl
  | succ n ih => rw [exchanges, inputs_append, inputs_interrupted, List.nil_append, ih]

theorem taken (ans : Answer (.read cap)) : inputs ans.log = raw ans.input := by
  unfold Answer.log
  induction ans.retries with
  | zero => exact List.append_nil _
  | succ n ih => rw [exchanges, inputs_append, inputs_interrupted, List.nil_append, ih]

theorem noOutput (ans : Answer (.read cap)) : outputWords ans.log = [] := by
  unfold Answer.log
  induction ans.retries with
  | zero => rfl
  | succ n ih => rw [exchanges, words_append, output_interrupted, List.nil_append, ih]

theorem written (ans : Answer (.write out bytes)) :
    outputWords ans.log =
      (if out = .stdout then (byteWords bytes).take ans.count.toNat else []) := by
  unfold Answer.log
  induction ans.retries with
  | succ n ih => rw [exchanges, words_append, output_interrupted, List.nil_append, ih]
  | zero =>
    cases out with
    | stderr => rfl
    | stdout =>
      rw [ite_eq_left rfl, Answer.count_eq]
      change ((if !Linux.isErrno ans.result then
        (raw bytes.data.data.toList).take ans.result.toNat else []) ++ []).map wordOfByte = _
      rw [List.append_nil, ans.errno, moved]
      cases ans.result.msb with
      | true => simp
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, raw, List.map_take, List.map_map]
        rfl

#print axioms taken
#print axioms written

end LeanExe.X86.StaticSum
