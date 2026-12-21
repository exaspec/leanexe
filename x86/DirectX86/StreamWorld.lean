module

public import DirectX86.ReadBuffer
public import DirectX86.WriteBuffer
public import DirectX86.CycleRun

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open LeanExe.Wasi Execution

def readReply (sys : System) (log : Log) (cap : UInt64) : SyscallReply :=
  let a := sys.answer log (.read cap)
  ⟨a.result,[raw a.input],none⟩

def writeReply (sys : System) (log : Log) (out : Output) (bs : LeanExe.Bytes) : SyscallReply :=
  ⟨(sys.answer log (.write out bs)).result,[],none⟩

def pack (bytes : List Byte) := Verified.Wasi.bytesOfList (bytes.map UInt8.ofBitVec)

theorem pack_raw (bytes : LeanExe.Bytes) : pack (raw bytes.data.data.toList) = bytes := by
  rcases bytes with ⟨⟨bs⟩⟩
  simp [pack,raw,Verified.Wasi.bytesOfList,List.map_map,Function.comp_def]

def reply (sys : System) (log : Log) : (q : Linux.Request) → Option q.Reply
  | .syscall .read [.value fd,.output room,.value cap] false =>
    if fd = 0 ∧ room = cap.toNat then some (readReply sys log (UInt64.ofBitVec cap)) else none
  | .syscall .write [.value fd,.input bytes,.value n] false =>
    if (fd = 1 ∨ fd = 2) ∧ n.toNat = bytes.length then
      some (writeReply sys log (if fd = 1 then .stdout else .stderr) (pack bytes))
    else none
  | _ => none

def streams (sys : System) : World interface Log where
  Initial _ w := w = []
  input w e := w ++ [e]
  describes w _ q := (reply sys w.dropLast q).isSome
  willReply w _ q := (reply sys w.dropLast q).isSome
  Replies w i q a w' := reply sys w.dropLast q = some a ∧ w' = w ++ [.reply i q a]
  Samples w i x v w' := w' = w ++ [.sample i x v]
  Moves _ _ _ _ := False
  willMove _ _ := false

variable {sys : System} {v : View interface State}

theorem passive : (streams sys).Passive :=
  .of_still (fun _ _ _ _ => id) (fun _ _ => rfl)

theorem log_eq {log w : Log} (r : (streams sys).Reachable log w) : w = log := by
  obtain ⟨_,first,start,steps⟩ := r
  change first = [] at start
  subst first
  induction steps with
  | start => rfl
  | silent _ step _ =>
    cases step with
    | internal h => exact False.elim h
  | event _ step ih =>
    cases step with
    | request | notice => exact congrArg (· ++ [_]) ih
    | reply h => exact h.2.trans (congrArg (· ++ [_]) ih)
    | sample h => exact h.trans (congrArg (· ++ [_]) ih)
    | act h => exact False.elim h

def outcome (output : List Byte) (status : Bits 32) : TraceSpec interface :=
  ⟨fun _ => True,fun log rc => Linux.output 1 log = output ∧ rc = .exited (status.slice 0 8),False⟩

variable {output : List Byte} {status : Bits 32}

theorem exchange {q : Linux.Request} {a : q.Reply} {fits : q.Reply → Prop}
    {P : q.Reply → View interface State → Prop}
    (answer : reply sys v.trace q = some a) (good : fits a)
    (next : P a (v.answered 0 q a)) :
    Exchange (streams sys) (outcome output status) 0 q fits v P where
  asked := trivial
  due _ reachable := by
    rw [log_eq reachable]
    simp [streams,View.asked,View.note,answer]
  offered _ reachable _ := by
    rw [log_eq reachable]
    exact ⟨a,good,_,by simp [View.asked,View.note,answer],rfl⟩
  answered b _ which := by
    obtain ⟨log,_,r,same,_⟩ := which
    have h : log.dropLast = v.trace := by simp [log_eq r,View.asked,View.note]
    rw [h,answer] at same
    cases Option.some.inj same
    exact ⟨trivial,next⟩

#print axioms exchange
end LeanExe.X86.StaticSum.Kernel
