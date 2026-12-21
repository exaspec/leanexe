module

public import DirectX86.LinuxExit
public import X86Demo.ProofInfra.Proofs.Start
public import X86User.Exec.Load

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {boot : Boot} {launch : Launch} {choice : LoaderChoices} {file : File}
    {s : UserMachine interface State}

theorem normal (p : Image) (l : Option Image) (stack vdso : PageRange) (n : Nat) :
    ((Load.pagesWith p l stack vdso).get n).any
      (fun m => m.writable && !m.executable && m.state == .lazyFree) = false := by
  rw [Load.pagesWith,Table.get_ofFn]
  split
  · simp
  split
  · rfl
  simp only [Load.mappingAt]
  cases Load.segmentAt p (n * pageBytes) with
  | some g => simp
  | none =>
    cases l with
    | none => rfl
    | some lib =>
      simp only [Option.bind_some]
      cases Load.segmentAt lib (n * pageBytes) <;> simp

theorem initial (loaded : Linux.load boot file launch choice = some s)
    (passes : launch.seccomp = .allowAll)
    (fds : ∀ n, n < 3 → n ∈ launch.descriptors)
    {ω : Type} (world : ω) :
    Ready s.kernel 0 ∧ Alone s.kernel.space.footprint ⟨s,world,[]⟩ 0 s.view := by
  simp only [Linux.load,Option.ite_none_right_eq_some] at loaded
  obtain ⟨_,parsed⟩ := loaded
  obtain ⟨elf,_,rfl⟩ := Option.map_eq_some_iff.mp parsed
  refine ⟨?_,ProcessImage.alone _ _⟩
  refine ⟨ProcessImage.plain (by rw [passes]; exact ⟨fun _ => rfl,fun _ => rfl⟩) (fds _ (by decide)),
    ProcessImage.has (fds 0 (by decide)) (by decide),
    ProcessImage.has (fds 2 (by decide)) (by decide),fun n => normal _ _ _ _ n,?_,?_,rfl⟩
  · change launch.seccomp.Passes .read
    rw [passes]
    exact fun _ => rfl
  · change launch.seccomp.Passes .exit
    rw [passes]
    exact fun _ => rfl

#print axioms initial

end LeanExe.X86.StaticSum.Kernel
