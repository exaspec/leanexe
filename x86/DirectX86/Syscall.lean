module

public import DirectX86.TransferLog
public import DirectX86.CallSemantics

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

def BufferOK (X : Setting) (v : MachineView) (addr : Nat) : Operation → Prop
  | .read cap => ∃ bs, bs.length = cap.toNat ∧ mapped X v addr bs
  | .write _ bs => PointsTo v.kernel.space X.footprint v.mem .read addr (raw bs.data.data.toList)

structure Issue (X : Setting) (op : Operation) (p next : U64) (x : Machine) : Prop where
  fetch : KernelEntry X x.a x.v next
  number : x.a.gpr.get .rax = Bits.ofNat 64 op.number
  fd : x.a.gpr.get .rdi = widen op.fd
  ptr : x.a.gpr.get .rsi = p
  amount : x.a.gpr.get .rdx = Bits.ofNat 64 op.requested
  low : p.toNat + op.requested ≤ taskSize
  fit : op.requested < 2^64
  access : BufferOK X x.v p.toNat op

def noted (v : MachineView) (log : Log) : MachineView := {v with trace := v.trace ++ log}

def transferred (v : MachineView) (p : U64) (data : List UInt8) : Operation → MachineView
  | .read _ => putBytes v p.toNat (raw data)
  | .write .. => v

def serviced (v : MachineView) (p : U64) (op : Operation) (result : U64) (input : List UInt8)
    (n : Nat) : MachineView :=
  noted (transferred v p input op) (exchanges op result input n)

def clobber (a : IntRegs) (next value rcx r11 : U64) (flags : Flags) : IntRegs :=
  {((a.set .rcx rcx).set .r11 r11).set .rax value with rip := next, flags := flags}

def silent (_ : Request Unit) (_ : Machine) (_ : Machine → Prop) := False

/-- One operation and any finite number of interrupted attempts.  Each
attempt checks the syscall instruction, registers, and memory anew. -/
inductive Attempts (X : Setting) (op : Operation) (p result : U64) (input : List UInt8)
    (post : Machine → Prop) : Nat → Machine → Prop
  | final {next x} : Issue X op p next x →
      (∀ rcx r11 f, f.df = x.a.flags.df →
        post ⟨clobber x.a next result rcx r11 f, serviced x.v p op result input 0, x.f⟩) →
      Attempts X op p result input post 0 x
  | again {n next x midway} : Issue X op p next x →
      (∀ rcx r11 f, f.df = x.a.flags.df →
        Runs X silent midway []
          ⟨clobber x.a next (-4) rcx r11 f, noted x.v op.interrupted, x.f⟩) →
      (∀ y, midway y → Attempts X op p result input post n y) →
      Attempts X op p result input post (n+1) x

inductive Process (X : Setting) (sys : System) (post : Machine → Prop) : Machine → Prop
  | done {x} : post x → Process X sys post x
  | step {x mid} : Instruction X x mid →
      (∀ y, mid y → Process X sys post y) → Process X sys post x
  | io {x op p mid} :
      (let ans := sys.answer x.v.trace op
       Attempts X op p ans.result ans.input mid ans.retries x) →
      (∀ y, mid y → Process X sys post y) → Process X sys post x

variable {X : Setting} {sys : System} {x : Machine} {P Q : Machine → Prop}

theorem Process.bind (run : Process X sys P x) (k : ∀ y, P y → Process X sys Q y) :
    Process X sys Q x := by
  induction run with
  | done h => exact k _ h
  | step h _ ih => exact .step h ih
  | io h _ ih => exact .io h ih

theorem Process.of_silent {xs : List (Request Unit)} (run : Runs X silent P xs x) :
    Process X sys P x := by
  induction run with
  | done h => exact .done h
  | compute h _ ih => exact .step h ih
  | callback h _ _ => exact False.elim h

theorem Process.ofPath {p : IntRegs → MachineView → Prop}
    (path : Loop.Path X p x.a x.v) (k : ∀ a v, p a v → Process X sys P ⟨a, v, x.f⟩) :
    Process X sys P x := by
  refine (Process.of_silent (of_path path x.f)).bind ?_
  rintro ⟨a, v, f⟩ ⟨run, eq⟩
  change f = x.f at eq
  subst f
  exact k a v run

theorem Process.of_runs {α} {host : Request α → Machine → (Machine → Prop) → Prop}
    {xs : List (Request α)} (run : Runs X host P xs x)
    (refineHost : ∀ r y p, host r y p → Process X sys p y) : Process X sys P x := by
  induction run with
  | done h => exact .done h
  | compute h _ ih => exact .step h ih
  | callback h _ ih => exact (refineHost _ _ _ h).bind ih

#print axioms Process.of_runs
#print axioms Process.ofPath

end LeanExe.X86.StaticSum
