module

public import DirectX86.ElfStack
public import X86User.Proofs.Load
public import X86User.Linux.Host

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

def initialMachine (s : UserMachine interface State) (u : UserRegs) : Machine :=
  ⟨intRegs u,s.view,simd u⟩

def initialSp (u : UserRegs) := (u.gpr.get .rsp).toNat

structure Started (e : Disk) (n : Nat) (X : Setting) (s : UserMachine interface State)
    (u : UserRegs) : Prop where
  ready : s.threads.get 0 = .ready u
  entry : EntryRegs (e.read 24 8) u
  memory : Loaded e X s.view
  low : initialSp u < 2^47
  aligned : initialSp u % 16 = 0
  above : ∀ a len, e.zeroFill a (len+1) = true → a + len + n < initialSp u
  slot : ∀ a, initialSp u ≤ a+n → a+8 ≤ initialSp u → ∃ w, Execution.word X s.view a w

variable {e : Disk} {n : Nat} {X : Setting} {s : UserMachine interface State}
  {h : Linux.Host} {os : Linux.Launch} {choice : LoaderChoices}

theorem Disk.started (file : e.accepted = true)
    (ready : Linux.Loaded s h.boot e.asFile os)
    (own : X.footprint = s.kernel.space.footprint)
    (pos : 0 < n) (stack : n ≤ os.stackBytes) : ∃ u, Started e n X s u := by
  obtain ⟨im,valid,rfl,wf⟩ := ready
  obtain ⟨bottom,upper,low,aligned⟩ := stack_bounds valid pos stack
  refine ⟨im.regs,rfl,(static_image (inImage_of_valid file valid) valid).2,
    loaded file valid wf own,low,aligned,?_,?_⟩
  · intro a len zero
    have below := below_stack file valid zero
    change _ < im.rsp
    omega
  · intro a first last
    change im.rsp ≤ a+n at first
    change a+8 ≤ im.rsp at last
    exact stack_word valid wf own (by omega) (by omega)

theorem Disk.loadable (file : e.accepted = true) (launch : os.valid = true) :
    Linux.loadable e.asFile os = true := by
  obtain ⟨image,parse,ok⟩ := (Option.any_eq_true _ _).mp file
  have static := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  simp [Linux.loadable,launch,parse,static]

theorem Disk.load (file : e.accepted = true) (launch : os.valid = true)
    (settings : h.settings.valid = true) (pid : isTaskId choice.pid = true) :
    ∃ s, Linux.load h.boot e.asFile os choice = some s ∧ Linux.Loaded s h.boot e.asFile os := by
  obtain ⟨image,parse,_⟩ := (Option.any_eq_true _ _).mp file
  have ok := loadable file launch
  have found : (Linux.load h.boot e.asFile os choice).isSome := by
    simp [Linux.load,ok,show h.boot.settings.valid = true from settings,pid,parse]
  obtain ⟨s,loaded⟩ := Option.isSome_iff_exists.mp found
  exact ⟨s,loaded,load_loaded loaded⟩

#print axioms Disk.started
#print axioms Disk.load

end LeanExe.X86.Link
