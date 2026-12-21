module

public import DirectX86.FairTransfer
public import DirectX86.KernelBoot
public import X86User.Proofs.Fair

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {output : List Byte} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}

def Uncut (sys : System) := ∀ log op, (sys.answer log op).retries = 0

theorem first {log op ptr phase r bs n}
    (plan : Scheduled sys log op ptr phase r bs n) (same : phase = .user) :
    r = (sys.answer log op).result ∧ bs = (sys.answer log op).input ∧
      n = (sys.answer log op).retries := by
  cases plan
  · exact ⟨rfl,rfl,rfl⟩
  · cases same

theorem Starts.of_execution {phase : Phase} (run : Executes X sys output status phase x)
    (direct : Uncut sys) (plain : phase = .user) :
    Starts X sys output status x := by
  induction run with
  | exit bytes call => exact .exit bytes call
  | step cycle _ ih => exact .compute cycle fun y p => ih y p plain
  | transfer issue plan _ ih =>
    obtain ⟨rfl,rfl,_⟩ := first plan plain
    exact .transfer issue fun c l f df => ih c l f df rfl
  | interrupt _ plan =>
    have impossible := (first plan plain).2.2.trans (direct _ _)
    cases impossible

abbrev booted (s : UserMachine interface State) : Closed interface State Log :=
  ⟨s,[],[]⟩

def ReachedExit (X : Setting) (sys : System) (s : UserMachine interface State)
    (output : List Byte) (status : Bits 32) : Prop :=
  ∃ r : Run x86Isa X.config X.scope.linux (streams sys) (booted s),
    r.Fair ∧ ∃ n, Linux.output 1 (r.state n).trace = output ∧
      (r.state n).status = some (.exited (status.slice 0 8))

theorem reaches_exit {s : UserMachine interface State}
    (h : Total x86Isa X.config X.scope.linux (streams sys) (booted s)
      fun _ => (outcome output status).post) :
    ReachedExit X sys s output status := by
  obtain ⟨run,fair,_⟩ := fairRunExists _ _ _ _ _ _ _ _ _ h.1.1 .start
  obtain ⟨n,finished⟩ := h.2 run fair
  have reached : Reachable x86Isa X.config X.scope.linux (streams sys) (booted s)
      (run.state n) := by
    clear finished
    induction n with
    | zero => rw [run.first]; exact .start
    | succ k ih => exact .step ih (run.step k)
  obtain ⟨rc,done⟩ := Option.isSome_iff_exists.mp finished
  have post := h.1.2 _ _ reached done
  exact ⟨run,fair,n,post.1,done.trans (congrArg some post.2)⟩

#print axioms Starts.of_execution
#print axioms reaches_exit

end LeanExe.X86.StaticSum.Kernel
