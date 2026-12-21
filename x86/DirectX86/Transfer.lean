module

public import DirectX86.DispatchError
public import Verified.Wasi.OracleHost
public import Demos.StreamFold.Observed
public import X86Demo.Output

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open LeanExe.Wasi

abbrev Log := List (X86.User.Event Linux.interface)

inductive Operation where
  | read (capacity : UInt64)
  | write (out : Output) (bytes : LeanExe.Bytes)

def Operation.requested : Operation → Nat
  | .read capacity => capacity.toNat
  | .write _ bs => bs.data.size

def Operation.number : Operation → Nat
  | .read _ => 0
  | .write .. => 1

def Operation.fd : Operation → UInt32
  | .read _ => 0
  | .write out _ => out.fd.toUInt32

def Operation.transfer (op : Operation) (r : U64) (data : List UInt8) (cut : Bool) : Log :=
  match op with
  | .read cap =>
    let q := Linux.Request.syscall .read [.value 0, .output cap.toNat, .value cap.toBitVec] cut
    [.request 0 q, .reply 0 q (⟨r, [raw data], none⟩ : Linux.SyscallReply)]
  | .write out bytes =>
    let q := Linux.Request.syscall .write [.value out.fd.toBitVec, .input (raw bytes.data.data.toList),
      .value (Bits.ofNat 64 bytes.data.size)] cut
    [.request 0 q, .reply 0 q (⟨r, [], none⟩ : Linux.SyscallReply)]

def Operation.interrupted (op : Operation) : Log := op.transfer (-4) [] true

def moved (r : U64) := if r.msb then 0 else r.toNat

structure Answer (op : Operation) where
  retries : Nat
  result : U64
  input : List UInt8
  terminal : result ≠ -4
  errno : Linux.isErrno result = result.msb
  bound : moved result ≤ op.requested
  size : input.length = if op.number = 0 then moved result else 0

structure System where
  answer : Log → (op : Operation) → Answer op

def exchanges (op : Operation) (r : U64) (data : List UInt8) : Nat → Log
  | 0 => op.transfer r data false
  | n+1 => op.interrupted ++ exchanges op r data n

variable {op : Operation} {r : U64} {data : List UInt8}

def Answer.log (answer : Answer op) : Log :=
  exchanges op answer.result answer.input answer.retries

def Answer.count (answer : Answer op) := UInt64.ofNat (moved answer.result)
def Answer.err (answer : Answer op) := (errorOf answer.result).toUInt64

theorem Answer.count_eq (answer : Answer op) :
    answer.count.toNat = moved answer.result := by
  have bound : moved answer.result < 2^64 := by
    unfold moved
    split
    · decide
    · exact BitVec.isLt _
  exact UInt64.toNat_ofNat_of_lt' bound

theorem Answer.err_small (answer : Answer op) : answer.err.toNat ≤ 76 := by
  unfold err errorOf
  split_ifs <;> decide

theorem Answer.err32 (answer : Answer op) :
    answer.err.toUInt32 = errorOf answer.result := by simp [err]

theorem Answer.write_count {out : Output} {bytes : LeanExe.Bytes}
    (answer : Answer (.write out bytes)) :
    Verified.Wasi.OracleHost.replyCount (.returned answer.err answer.count)
      answer.count.toUInt32 = countOf answer.result := by
  unfold Verified.Wasi.OracleHost.replyCount countOf err errorOf count moved
  split_ifs <;> first | rfl | simp_all

theorem Answer.read_count {cap : UInt64} (answer : Answer (.read cap)) :
    Verified.Wasi.OracleHost.replyCount (.returned answer.err (Verified.Wasi.bytesOfList answer.input))
      (UInt32.ofNat answer.input.length) = countOf answer.result := by
  have eq : answer.input.length = moved answer.result := by simpa [Operation.number] using answer.size
  rw [eq]
  unfold Verified.Wasi.OracleHost.replyCount countOf err errorOf moved
  split_ifs <;> rfl

#print axioms Answer.read_count
#print axioms Answer.write_count

end LeanExe.X86.StaticSum
