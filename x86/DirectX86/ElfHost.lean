module

public import DirectX86.ElfStart
public import X86User.Proofs.Interp
public import X86User.Proofs.ValidHost
public import X86Demo.ProofInfra.Proofs.Program

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

def Disk.setting (e : Disk) (h : Linux.Host) (s : UserMachine interface State)
    (small : 9 * e.size + 2^22 < 0x555555554000) : Setting :=
  ⟨h.config,.alone,s.kernel.space.footprint,(e.bytes 0 e.size).map UInt8.toBitVec,
    by simpa [bytes] using small,[]⟩

def commandLine (name : List Byte) : Linux.Launch where
  path := name
  args := [name]
  env := []
  stackLimit := 0x800000
  auxv := []
  blocked := 0
  ignored := 0
  seccomp := .allowAll
  interpreter := .ofList []
  fixedLayout := false
  descriptors := [0,1,2]
  lowestFds := true
  fdLimit := none
  refusals := []
  keepsIds := true

def zen : Linux.Host := plainHost 0 (.measured .zen4)

theorem zen_config : zen.Valid (.measured .zen4) ∧ Budget.restartSafe zen.config ∧
    zen.config.Supports processorFeatures := by
  refine ⟨plain_valid (by decide),?_,?_⟩
  · unfold Budget.restartSafe
    decide +kernel
  · intro j
    have : j = 0 := @Subsingleton.elim (Fin 1) _ j 0
    subst j
    decide +kernel

variable {e : Disk} {n : Nat} {X : Setting} {s : UserMachine interface State} {u : UserRegs}
  {h : Linux.Host} {os : Linux.Launch} {choice : LoaderChoices}

theorem Started.ordinary (ready : Started e n X s u) (root : Nat) :
    Ordinary X.config ⟨u,X.config.systemRegs root,.initial⟩ :=
  ⟨ready.entry.plain,X.config.userMode _,rfl⟩

theorem Disk.boot (file : e.accepted = true)
    (small : 9 * e.size + 2^22 < 0x555555554000) (launch : os.valid = true)
    (settings : h.settings.valid = true) (pid : isTaskId choice.pid = true)
    (pos : 0 < n) (enough : n ≤ os.stackBytes) :
    ∃ s u, Linux.load h.boot e.asFile os choice = some s ∧
      Started e n (e.setting h s small) s u := by
  obtain ⟨s,found,loaded⟩ := load file launch settings pid
  obtain ⟨u,ok⟩ := started (X := e.setting h s small) file loaded rfl pos enough
  exact ⟨s,u,found,ok⟩

#print axioms zen_config
#print axioms Started.ordinary
#print axioms Disk.boot

end LeanExe.X86.Link
