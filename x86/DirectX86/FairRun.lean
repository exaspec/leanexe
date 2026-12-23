module

public import DirectX86.FairTransfer
public import DirectX86.KernelBoot
public import DirectX86.RunTrace
public import DirectX86.IoTrace

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {observe : Log → Prop} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}

def Uncut (sys : System) := ∀ log op, (sys.answer log op).retries = 0

theorem first {log op ptr phase r bs n}
    (plan : Scheduled sys log op ptr phase r bs n) (same : phase = .user) :
    r = (sys.answer log op).result ∧ bs = (sys.answer log op).input ∧
      n = (sys.answer log op).retries := by
  cases plan
  · exact ⟨rfl,rfl,rfl⟩
  · cases same

theorem Starts.of_execution {phase : Phase} (run : Executes X sys observe status phase x)
    (direct : Uncut sys) (plain : phase = .user) :
    Starts X sys observe status x := by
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
    (observe : Log → Prop) (status : Bits 32) : Prop :=
  ∃ r : Run x86Isa X.config X.scope.linux (streams sys) (booted s),
    r.Fair ∧ ∃ n, observe (r.state n).trace ∧
      (r.state n).status = some (.exited (status.slice 0 8))

theorem reaches_exit {s : UserMachine interface State}
    (h : Total x86Isa X.config X.scope.linux (streams sys) (booted s)
      fun _ => (outcome observe status).post) :
    ReachedExit X sys s observe status := by
  obtain ⟨run,fair,_,n,_,_,_,_,done,post⟩ := RunTrace.complete h .start
  exact ⟨run,fair,n,post.1,done.trans (congrArg some post.2)⟩

def Prefixes (X : Setting) (sys : System) (s : UserMachine interface State)
    (expected : Log) (input : List UInt8) (values : List Int) :=
  ∀ t, Reachable x86Isa X.config X.scope.linux (streams sys) (booted s) t →
    t.trace <+: expected ∧ inputs t.trace <+: raw input ∧ Linux.output 1 t.trace <+: stdout values

theorem prefixes {s : UserMachine interface State} {input : List UInt8} {values : List Int}
    {schedule : Schedule} {expected : Log}
    (h : Total x86Isa X.config X.scope.linux (streams (schedule.system input)) (booted s)
      fun _ => (outcome (fun log => History (schedule.system input) log ∧ Printed expected values log)
        status).post) :
    Prefixes X (schedule.system input) s expected input values := by
  intro t seen
  obtain ⟨_,_,_,_,_,_,_,pre,_,⟨past,eq,writes⟩,_⟩ := RunTrace.complete h seen
  rw [← eq, ← writes]
  exact ⟨pre,(inputs_prefix pre).trans ⟨_,past.reads⟩,RunTrace.output pre⟩

#print axioms prefixes
#print axioms Starts.of_execution
#print axioms reaches_exit

end LeanExe.X86.StaticSum.Kernel
