module

public import DirectX86.SystemCycle
public import DirectX86.StaticResult

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

inductive Phase where
  | user
  | retry (op : Operation) (ptr result : U64) (input : List UInt8) (left : Nat)

inductive Scheduled (sys : System) (log : Log) (op : Operation) (ptr : U64) :
    Phase → U64 → List UInt8 → Nat → Prop
  | first : Scheduled sys log op ptr .user (sys.answer log op).result
      (sys.answer log op).input (sys.answer log op).retries
  | retry {r bs n} : Scheduled sys log op ptr (.retry op ptr r bs n) r bs n

structure Entered (X : Setting) (op : Operation) (p next : U64) (x : Machine) : Prop where
  cycle : ToKernel X x next (RequestAt op p)
  low : p.toNat + op.requested ≤ taskSize
  fit : op.requested < 2^64
  buffer : BufferOK X x.v p.toNat op

inductive Executes (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32) :
    Phase → Machine → Prop
  | exit {x} : observe x.v.trace →
      ToKernel X x (pc base 0x137) (ExitAt status) → Executes X sys observe status .user x
  | step {x mid phase} : UserCycle X x mid →
      (∀ y, mid y → Executes X sys observe status phase y) → Executes X sys observe status phase x
  | transfer {x phase op p next r bs} : Entered X op p next x →
      Scheduled sys x.v.trace op p phase r bs 0 →
      (∀ rcx r11 f, f.df = x.a.flags.df → Executes X sys observe status .user
        ⟨clobber x.a next r rcx r11 f,serviced x.v p op r bs 0,x.f⟩) →
      Executes X sys observe status phase x
  | interrupt {x phase op p next r bs n} : Entered X op p next x →
      Scheduled sys x.v.trace op p phase r bs (n+1) →
      (∀ rcx r11 f, f.df = x.a.flags.df → Executes X sys observe status (.retry op p r bs n)
        ⟨clobber x.a next (-4) rcx r11 f,noted x.v op.interrupted,x.f⟩) →
      Executes X sys observe status phase x

variable {X : Setting} {sys : System} {observe : Log → Prop} {status : Bits 32}
  {op : Operation} {ptr next r : U64} {bs : List UInt8} {n : Nat}
  {P : Machine → Prop} {x : Machine} {phase : Phase}

theorem Issue.entered (h : Issue X op ptr next x) : Entered X op ptr next x :=
  ⟨h.cycle,h.low,h.fit,h.access⟩

theorem Executes.silent {xs} (run : Runs X silent P xs x)
    (done : ∀ y, P y → Executes X sys observe status phase y) :
    Executes X sys observe status phase x := by
  induction run with
  | done h => exact done _ h
  | compute step _ ih => exact .step step.cycle ih
  | callback h => exact False.elim h

theorem Attempts.cycles (calls : Attempts X op ptr r bs P n x)
    (plan : Scheduled sys x.v.trace op ptr phase r bs n)
    (done : ∀ y, P y → Executes X sys observe status .user y) :
    Executes X sys observe status phase x := by
  induction calls generalizing phase with
  | final issue post =>
    exact .transfer issue.entered plan fun c l f df => done _ (post c l f df)
  | again issue interrupted _ ih =>
    refine .interrupt issue.entered plan fun c l f df => ?_
    exact .silent (interrupted c l f df) fun y hit => ih y hit .retry

theorem Process.cycles {expected values code}
    (run : Process X sys (Finished X expected values code) x) :
    Executes X sys (Printed expected values) code.toUInt32.toBitVec .user x := by
  induction run with
  | done h => exact .exit h.1 (Exits.cycle h.2)
  | step step _ ih => exact .step step.cycle ih
  | io issue _ ih => exact Attempts.cycles issue .first ih

#print axioms Attempts.cycles
#print axioms Process.cycles

end LeanExe.X86.StaticSum
