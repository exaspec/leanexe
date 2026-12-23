module

public import DirectX86.CycleRun

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StaticSum

open Dispatch Execution

inductive History (sys : System) : Log → Prop
  | empty : History sys []
  | next {log} (op : Operation) : History sys log → History sys (log ++ (sys.answer log op).log)

variable {sys : System} {log : Log} {input : List UInt8} {schedule : Schedule}

def MayFail (good sys : System) :=
  ∀ log op, sys.answer log op = good.answer log op ∨ (sys.answer log op).result.msb = true

theorem History.reads_mayFail (faults : MayFail (schedule.system input) sys) (h : History sys log) :
    inputs log ++ raw (remaining input log) = raw input := by
  induction h with
  | empty => rfl
  | @next log op _ ih =>
    rw [inputs_append]
    cases op with
    | write out bs => simpa only [remaining, inputs_append, noInput, List.append_nil] using ih
    | read cap =>
      let a := sys.answer log (.read cap)
      have size : a.input = (remaining input log).take a.input.length := by
        rcases faults log (.read cap) with same | bad
        · simp [a, same, Schedule.system, success]
        · have zero : a.input.length = 0 := by
            simpa [moved, Operation.number, bad, a] using a.size
          simp [List.length_eq_zero_iff.mp zero]
      rw [read_extends log a size] at ih
      rw [taken, List.append_assoc]
      simpa only [raw, List.map_append] using ih

theorem History.reads (h : History (schedule.system input) log) :
    inputs log ++ raw (remaining input log) = raw input :=
  h.reads_mayFail (schedule := schedule) (fun _ _ => .inl rfl)

theorem inputs_prefix {a b : Log} (h : a <+: b) : inputs a <+: inputs b := by
  obtain ⟨suffix,rfl⟩ := h
  rw [inputs_append]
  exact ⟨_,rfl⟩

theorem cycle_trace {X : Setting} {x : Machine} {post : Machine → Prop}
    (step : UserCycle X x post) : UserCycle X x (fun y => post y ∧ y.v.trace = x.v.trace) := by
  obtain ⟨ready,start,cycle⟩ := step
  refine ⟨fun y => ready y ∧ y.v.trace = x.v.trace,⟨start,rfl⟩,?_⟩
  rintro y ⟨ok,eq⟩ j r mode regs
  refine weaken_wp (cycle y ok j r mode regs) ?_ ?_
  · rintro u z ⟨a,b,c,⟨done,h⟩|⟨stall,h⟩⟩
    · exact ⟨a,b,c,.inl ⟨done,h,eq⟩⟩
    · exact ⟨a,b,c,.inr ⟨stall,h,eq⟩⟩
  · rintro e z ⟨delay,⟨saved,h⟩|⟨progress,h⟩,fault⟩
    · exact ⟨delay,.inl ⟨saved,h,eq⟩,fault⟩
    · exact ⟨delay,.inr ⟨progress,h,eq⟩,fault⟩

def AtPhase (sys : System) (log : Log) : Phase → Prop
  | .user => History sys log
  | .retry op _ r bs n => History sys (log ++ exchanges op r bs n)

theorem Scheduled.history {op : Operation} {ptr r bs n phase}
    (plan : Scheduled sys log op ptr phase r bs n) (seen : AtPhase sys log phase) :
    History sys (log ++ exchanges op r bs n) := by
  cases plan with
  | first => exact History.next op seen
  | retry => exact seen

theorem Executes.history {X : Setting} {observe : Log → Prop} {status : Bits 32}
    {phase : Phase} {x : Machine} (run : Executes X sys observe status phase x)
    (seen : AtPhase sys x.v.trace phase) :
    Executes X sys (fun log => History sys log ∧ observe log) status phase x := by
  induction run with
  | exit good call => exact .exit ⟨seen,good⟩ call
  | step cycle _ ih =>
    refine .step (cycle_trace cycle) ?_
    rintro y ⟨p,eq⟩
    exact ih y p (eq.symm ▸ seen)
  | @transfer x phase op p next r bs enter plan _ ih =>
    refine .transfer enter plan fun c l f df => ih c l f df ?_
    have full := plan.history seen
    cases op <;> exact full
  | interrupt enter plan _ ih =>
    refine .interrupt enter plan fun c l f df => ih c l f df ?_
    simpa only [AtPhase,noted,List.append_assoc,exchanges] using plan.history seen

#print axioms Executes.history
#print axioms History.reads
#print axioms cycle_trace

end LeanExe.X86.StaticSum
