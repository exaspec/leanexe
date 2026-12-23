module

public import X86Demo.ProofInfra.Proofs.Program

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {ω : Type} {W : World interface ω} {i : Nat} {goal : TraceSpec interface}
    {f : Footprint} {S : Scope} {v : View interface State} {u : UserRegs}
    {Q : UserRegs → View interface State → Prop}

structure Ready (s : State) (i : Nat) : Prop extends State.Plain s i where
  input : s.Has i 0
  err : s.Has i 2
  fresh : ∀ n, s.lazyFree n = false
  reads : (s.task i).seccomp.Passes .read
  exits : (s.task i).seccomp.Passes .exit
  locks : s.piLocks = []

theorem Ready.last {s : State} (p : Ready s i) : (removeTask i s).tasks = [] := by
  have own := p.own
  unfold State.task at own
  cases e : s.tasks.find? (·.thread == i) <;> rw [e] at own
  · simp [removeTask, own, KernelTask.new]
  · simpa [removeTask, own] using List.find?_some e

theorem Ready.bare {s : State} (p : Ready s i) :
    s.writesFiles = false ∧ s.alone = true ∧ (s.task i).clearChildTid = 0#64 ∧
    (s.task i).robustList = 0#64 := by
  have hidden := p.unseen
  rw [State.exitObservable,p.own] at hidden
  simp at hidden
  exact ⟨hidden.1.1,hidden.1.2,hidden.2.1⟩

private theorem synced {status : ExitStatus} (root : v.kernel.isRoot = true)
    (alone : v.kernel.alone = true) (clear : v.kernel.groupExit = none)
    (silent : v.kernel.writesFiles = false) (post : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q
      ((toWord (syncAndExit i status)).bind (syscallReturn i u)) [] v := by
  refine ⟨⟨rfl,id⟩,?_⟩
  simp only [KernelProg.bind,silent]
  exact processEnd_wp root alone (by rw [setGroupExit,clear]; rfl) post

theorem exit_wp (p : Ready v.kernel i) (number : u.gpr.get .rax = 60#64)
    (post : goal.post v.trace (.exited ((u.gpr.get .rdi).slice 0 8))) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp number p.exits rfl ?_
  rw [dispatch,callNumber,number]
  change KernelProgWp _ _ _ _ _ _
    ((toWord (exitThread i (.exited ((u.gpr.get .rdi).slice 0 8)))).bind (syscallReturn i u)) [] v
  refine ⟨⟨rfl, fun _ => switchTo_alone p.bare.2.1⟩,?_⟩
  simp only [KernelProg.bind, p.last, releaseThreadMemory, exitRobustList, p.bare,
    ThreadGroup.dying, p.alive]
  refine ⟨⟨rfl,id⟩,?_⟩
  simp only [KernelProg.bind, show (removeTask i v.kernel).piLocks = [] from p.locks,
    List.map_nil, List.length_nil]
  refine ⟨⟨rfl,fun _ => switchTo_alone p.bare.2.1⟩,?_⟩
  exact synced (u := u) p.root p.bare.2.1 p.alive p.bare.1 post

#print axioms exit_wp

end LeanExe.X86.StaticSum.Kernel
