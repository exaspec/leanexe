import DirectX86.StaticLoader
import DirectX86.StaticLaunch
import DirectX86.StaticRun
import DirectX86.StaticErrors
import DirectX86.StaticBounds
import DirectX86.FairRun
import DirectX86.LinkedBodies

namespace LeanExe.X86.StaticSum
open Demos.RunningSum Execution X86.Demo SumFile Link

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem file_budget (sys : System) : Budgeted installed sys :=
  fun _ start => SumFile.stack artifacts (Nat.le_refl _) start

#print axioms file_budget

theorem installed_execution :
    Implements sum installed :=
  Sim.linked artifacts (by decide +kernel) command.validity exact_object

theorem program
    {sys : System}
    {input : List UInt8} {rank : Log → Nat} (os : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    {X : Setting} {top : Nat} {x : Machine} (launch : Launch elf X top x)
    (clean : x.v.trace = []) :
    ∃ values status expected, InputValues (input.map UInt8.toUInt64) values status ∧
      StartResult sys values status expected ∧
      Executes X sys (fun log => History sys log ∧ Printed expected values log) status.toUInt32.toBitVec .user x := by
  obtain ⟨values, status, expected, parsed, ends⟩ := source os bounds limits room
  have run := launch.result file_layout clean installed_execution (file_budget sys) parsed ends
  exact ⟨values, status, expected, parsed, ends, run.cycles.history (by rw [clean]; exact History.empty)⟩

open _root_.X86.User in
theorem linux
    {sys : System} {input : List UInt8} {rank : Log → Nat} (os : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    (choices : Linux.LoaderChoices) (pid : Linux.isTaskId choices.pid = true) :
    ∃ s u values status expected, Linux.load zen.boot elf.asFile invocation choices = some s ∧
      Started elf invocation.stackBytes (elf.setting zen s small) s u ∧
      InputValues (input.map UInt8.toUInt64) values status ∧
      StartResult sys values status expected ∧
      Executes (elf.setting zen s small) sys (fun log => History sys log ∧ Printed expected values log)
        status.toUInt32.toBitVec .user (initialMachine s u) := by
  obtain ⟨s,u,found,ready⟩ := startup choices pid
  have launch := Launch.of_started file_layout ready (by rw [stack_bytes]; decide)
    zen_config.2.1 zen_config.2.2
  obtain ⟨values,status,expected,read,ends,run⟩ := program os bounds limits room launch rfl
  exact ⟨s,u,values,status,expected,found,ready,read,ends,run⟩

open _root_.X86 _root_.X86.User in
private theorem kernel_total {sys : System} {choices : Linux.LoaderChoices}
    {s : UserMachine Linux.interface Linux.State} {u : UserRegs} {observe : Log → Prop}
    {status : Bits 32} (load : Linux.load zen.boot elf.asFile invocation choices = some s)
    (h : Started elf invocation.stackBytes (elf.setting zen s small) s u)
    (direct : Kernel.Uncut sys)
    (run : Executes (elf.setting zen s small) sys observe status .user (initialMachine s u)) :
    Total x86Isa zen.config Linux.Scope.alone.linux (Kernel.streams sys) (Kernel.booted s)
      fun _ => (Kernel.outcome observe status).post := by
  have fds : ∀ n, n < 3 → n ∈ invocation.descriptors := by
    intro n small
    simp only [invocation,commandLine,List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨idle,alone⟩ := Kernel.initial load rfl fds ([] : Log)
  have ends := Kernel.Starts.of_execution run direct rfl
  exact ends.total s.kernel.space.footprint_valid alone h.ready h.entry.plain idle

open _root_.X86 _root_.X86.User in
theorem linux_outcome (choices : Linux.LoaderChoices) (pid : Linux.isTaskId choices.pid = true) :
    ∃ s, Linux.load zen.boot elf.asFile invocation choices = some s ∧
      ∀ sys : System, Kernel.Uncut sys → ∀ fuel z code,
        ExitResult (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env) z code →
        let observe := fun log => History sys log ∧ SameIO z log
        Total x86Isa zen.config Linux.Scope.alone.linux (Kernel.streams sys) (Kernel.booted s)
          (fun _ => (Kernel.outcome observe code).post) ∧
        Kernel.ReachedExit (elf.setting zen s small) sys s observe code ∧
        ∀ t, Reachable x86Isa zen.config Linux.Scope.alone.linux (Kernel.streams sys)
          (Kernel.booted s) t → t.trace <+: z.world.log := by
  obtain ⟨s,u,load,h⟩ := startup choices pid
  have launch := Launch.of_started file_layout h (by rw [stack_bytes]; decide)
    zen_config.2.1 zen_config.2.2
  refine ⟨s,load,?_⟩
  intro sys direct fuel z code ends
  have r := Launch.outcome launch file_layout rfl installed_execution (file_budget sys) ends
  have run := (Process.cycles r).history History.empty
  have whole := kernel_total load h direct run
  refine ⟨whole,Kernel.reaches_exit whole,?_⟩
  intro t seen
  obtain ⟨_,_,_,_,_,_,_,pre,_,⟨_,eq,_⟩,_⟩ := RunTrace.complete whole seen
  exact eq ▸ pre

#print axioms linux_outcome

def io (input : List UInt8) (read write : Log → Nat) :=
  (Schedule.mk read write (fun _ _ => 0)).system input

open _root_.X86 _root_.X86.User in
def LinuxResult (input : List UInt8) (read write : Log → Nat) (choices : Linux.LoaderChoices) :=
  let sys := io input read write
  ∃ s values status expected, Linux.load zen.boot elf.asFile invocation choices = some s ∧
    InputValues (input.map UInt8.toUInt64) values status ∧
    StartResult sys values status expected ∧
    Total x86Isa zen.config Linux.Scope.alone.linux (Kernel.streams sys) (Kernel.booted s)
      (fun _ log code => (History sys log ∧ Printed expected values log) ∧
        code = .exited status.toUInt8.toBitVec) ∧
    Kernel.Prefixes (elf.setting zen s small) sys s expected input values ∧
    Kernel.ReachedExit (elf.setting zen s small) sys s
      (fun log => History sys log ∧ Printed expected values log) status.toUInt32.toBitVec

open _root_.X86 _root_.X86.User in
theorem linux_total
    {input : List UInt8} (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    (read write : Log → Nat) (choices : Linux.LoaderChoices)
    (pid : Linux.isTaskId choices.pid = true) :
    LinuxResult input read write choices := by
  let schedule := Schedule.mk read write (fun _ _ => 0)
  have direct : Kernel.Uncut (io input read write) := by
    intro log op
    cases op <;> rfl
  obtain ⟨s,u,values,status,expected,load,h,parsed,result,run⟩ := linux (schedule.reliable input)
    bounds limits room choices pid
  have whole := kernel_total load h direct run
  refine ⟨s,values,status,expected,load,parsed,result,?_,Kernel.prefixes (schedule := schedule) whole,
    Kernel.reaches_exit whole⟩
  rcases parsed.status with rfl|rfl <;> exact whole

open _root_.X86.User in
theorem linux_lines {input : List UInt8} (count : input.length < 10^20)
    (sizes : ∀ line ∈ Demos.StreamFold.Model.lines (input.map UInt8.toUInt64), line.size ≤ lineLimit)
    (read write : Log → Nat) (choices : Linux.LoaderChoices)
    (pid : Linux.isTaskId choices.pid = true) :
    LinuxResult input read write choices := by
  obtain ⟨bounds, limits, room⟩ := stream_limits count sizes
  exact linux_total bounds limits room read write choices pid

open _root_.X86.User in
theorem linux_bytes {input : List UInt8} (small : input.length ≤ lineLimit)
    (read write : Log → Nat) (choices : Linux.LoaderChoices)
    (pid : Linux.isTaskId choices.pid = true) :
    LinuxResult input read write choices :=
  linux_lines (byte_limits small).1 (byte_limits small).2 read write choices pid

open _root_.X86 _root_.X86.User in
theorem linux_stdio {input : List UInt8} (count : input.length < 10^20)
    (sizes : ∀ line ∈ Demos.StreamFold.Model.lines (input.map UInt8.toUInt64), line.size ≤ lineLimit) :
    ∃ values status, InputValues (input.map UInt8.toUInt64) values status ∧
      ∀ choices : Linux.LoaderChoices, Linux.isTaskId choices.pid = true →
      ∃ s, Linux.load zen.boot elf.asFile invocation choices = some s ∧
        ∀ read write : Log → Nat,
        let world := Kernel.streams (io input read write)
        (∃ r : Run x86Isa zen.config Linux.Scope.alone.linux world (Kernel.booted s), r.Fair) ∧
        Total x86Isa zen.config Linux.Scope.alone.linux world (Kernel.booted s)
          (fun _ log code => Linux.output 1 log = stdout values ∧
            code = .exited status.toUInt8.toBitVec) := by
  obtain ⟨values,status,parsed⟩ := inputValues_exist (stream_limits count sizes).1
  refine ⟨values,status,parsed,?_⟩
  intro choices pid
  obtain ⟨s,_,load,_⟩ := startup choices pid
  refine ⟨s,load,?_⟩
  intro read write
  obtain ⟨t,_,_,_,loaded,same,_,whole,_,run,fair,_⟩ := linux_lines count sizes read write choices pid
  cases Option.some.inj (load.symm.trans loaded)
  obtain ⟨rfl,rfl⟩ := inputValues_unique parsed same
  refine ⟨⟨run,fair⟩,⟨whole.1.1,?_⟩,whole.2⟩
  intro state code seen done
  obtain ⟨⟨_,_,out⟩,exitCode⟩ := whole.1.2 state code seen done
  exact ⟨out,exitCode⟩

open _root_.X86 _root_.X86.User in
theorem linux_failures {input : List UInt8} (count : input.length < 10^20)
    (sizes : ∀ line ∈ Demos.StreamFold.Model.lines (input.map UInt8.toUInt64), line.size ≤ lineLimit) :
    ∃ values normal, InputValues (input.map UInt8.toUInt64) values normal ∧
      ∀ choices : Linux.LoaderChoices, Linux.isTaskId choices.pid = true →
      ∃ s, Linux.load zen.boot elf.asFile invocation choices = some s ∧
        ∀ (read write : Log → Nat) (sys : System),
        MayFail (io input read write) sys → Kernel.Uncut sys →
        ∃ code log, History sys log ∧
        ((code = normal ∧ Linux.output 1 log = stdout values) ∨
          (Failed sys code log ∧ Linux.output 1 log <+: stdout values)) ∧
        Total x86Isa zen.config Linux.Scope.alone.linux (Kernel.streams sys) (Kernel.booted s)
          (fun _ trace status => trace = log ∧ status = .exited code.toUInt8.toBitVec) ∧
        Kernel.Prefixes (elf.setting zen s small) sys s log input values ∧
        Kernel.ReachedExit (elf.setting zen s small) sys s (· = log) code.toUInt32.toBitVec := by
  obtain ⟨bounds,limits,room⟩ := stream_limits count sizes
  obtain ⟨values,normal,parsed⟩ := inputValues_exist bounds
  refine ⟨values,normal,parsed,?_⟩
  intro choices pid
  obtain ⟨s,load,runs⟩ := linux_outcome choices pid
  refine ⟨s,load,?_⟩
  intro read write sys faults direct
  let schedule := Schedule.mk read write (fun _ _ => 0)
  obtain ⟨fuel,final,code,executed,exit,result⟩ :=
    stream_source (schedule.reliable input) faults bounds limits room parsed
  obtain ⟨_,clean,low⟩ := result.status parsed.status
  have ends : ExitResult (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env)
      final.host code.toUInt32.toBitVec := by
    rw [executed fuel (Nat.le_refl _)]
    simpa [Files.status, exit, clean] using (ExitResult.trap (st := final) (msg := Verified.Wasi.exitTrap))
  obtain ⟨total,⟨run,fair,n,⟨history,eq,out⟩,done⟩,prefixes⟩ := runs sys direct fuel _ _ ends
  rw [eq] at history out
  rw [← out] at result
  refine ⟨code,final.host.world.log,history,result.bytes,⟨⟨total.1.1,?_⟩,total.2⟩,?_,
    run,fair,n,eq,done⟩
  · intro state rc seen stopped
    obtain ⟨⟨_,same,_⟩,status⟩ := total.1.2 state rc seen stopped
    exact ⟨same,status.trans (congrArg _ low)⟩
  · intro t seen
    have pre := prefixes t seen
    have written : Linux.output 1 final.host.world.log <+: stdout values :=
      result.bytes.elim (fun h => h.2 ▸ List.prefix_refl _) And.right
    exact ⟨pre,(inputs_prefix pre).trans ⟨_,history.reads_mayFail (schedule := schedule) faults⟩,
      (RunTrace.output pre).trans written⟩

#print axioms linux_failures

#print axioms linux_stdio
#print axioms linux_bytes
#print axioms linux_lines
#print axioms linux_total
#print axioms linux
#print axioms installed_execution
#print axioms program

end LeanExe.X86.StaticSum
