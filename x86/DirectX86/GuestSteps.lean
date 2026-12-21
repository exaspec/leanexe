module

public import DirectX86.UserRequests
public import DirectX86.Response

@[expose] public section

open X86 X86.User X86.User.Linux X86.Demo
namespace LeanExe.X86.Execution.SingleThread

set_option maxRecDepth 12000

variable {X : Setting}

private def regs (x : Machine) : UserRegs where
  gpr := x.a.gpr
  rip := x.a.rip
  flags := x.a.flags
  systemFlags := { SystemFlags.ofBits X86_EFLAGS_IF with rf := true }
  cs := .flatCode64 (.ofBits USER_CS) ring3
  ss := .flatData (.ofBits USER_DS) ring3
  es := .null ring0
  ds := .null ring0
  fs := .null ring0
  gs := .null ring0
  vec := x.f.vec
  mask := .const 0#64
  x87 := .initial
  mxcsr := x.f.mxcsr
  tiles := .initial
  pkru := 0#32
  ssp := 0#64

/-- The instruction rule holds for both values of RF.  With RF set, a retry
without progress cannot satisfy `Stalled`. -/
theorem possible {x : Machine} {post : Machine → Prop} (insn : Instruction X x post) :
    ∃ y, post y := by
  let r : Regs := ⟨regs x,X.config.systemRegs 0,.initial⟩
  have o : Ordinary X.config r :=
    ⟨⟨rfl,rfl,rfl,rfl,by simp only [nullDataSegments,r,regs]; decide,
      show 0 < 2^47 - pageBytes from by decide⟩,X.config.userMode 0,rfl⟩
  obtain ⟨_,here,run⟩ := insn.cycle
  obtain ⟨_,_,_,⟨_,_,_,done⟩,_⟩ := finish (X := X) (k := x.v.kernel)
    (fun _ _ fault => fault.1) (run x here 0 r o ⟨rfl,rfl⟩)
  exact ⟨_, (done.resolve_right (fun stalled => Bool.noConfusion stalled.1.1)).2⟩

theorem result {α : Type} {m : Wasm.Module} {im : Native.Image} {s : Site}
    {h : Host α} {n : Nat} {xs : List (Request α)} {post : Machine → Prop} {x : Machine}
    (run : Execution.Runs X (callbackAt m im X s h n) post xs x) : ∃ y, post y := by
  induction run with
  | done now => exact ⟨_,now⟩
  | compute step _ ih =>
    obtain ⟨_,ready⟩ := possible step
    exact ih _ ready
  | callback reply _ ih =>
    obtain ⟨y,hit⟩ := reply.realized
    exact ih y hit

#print axioms result

structure Boundary where
  regs : UserRegs
  view : Dispatch.MachineView
  plain : Plain regs
  current : switchTo 0 view.kernel = view.kernel

def Boundary.guest (a : Boundary) : Machine := ⟨intRegs a.regs,a.view,simd a.regs⟩
def Boundary.process (a : Boundary) := atThread a.view.kernel (.ready a.regs) (.initial a.view.mem)

def Retired (X : Setting) (a b : Boundary) :=
  b.view.kernel = a.view.kernel ∧ b.view.trace = a.view.trace ∧
  ∃ mid, (quiet X).Reachable a.process mid ∧ quiet X mid (.commit 0) b.process

variable {a b c : Boundary} {ready post : Machine → Prop}

theorem cycle (j : Fin (X.config.lastCore + 1))
    (run : ∀ j r, Ordinary X.config r → agrees a.guest.a a.guest.f r.user →
      User.Wp X.config a.view.kernel.space X.footprint (After X a.guest ready post r)
        (MappedFault X a.guest ready post r)
        ((cycleWithin (fun _ _ _ => true)).run (X.config.cfg.cpu j) r) ⟨r,a.view.mem,false⟩) :
    ∃ b, Retired X a b ∧ (post b.guest ∨
      a.regs.systemFlags.rf = false ∧ b.regs.systemFlags.rf = true ∧ ready b.guest) := by
  let tiles := X.scope.linux.hasTiles a.view.kernel 0
  let r : Regs := ⟨a.regs,{ X.config.systemRegs 0 with
    xfd := X.config.xfdValue (tiles.getD false) },.initial⟩
  have mode : ThreadMode X.config tiles r.system := X.config.threadMode 0 tiles
  have o : Ordinary X.config r := ⟨a.plain,mode.1,rfl⟩
  have start : quiet X a.process (.progress 0)
      (inside a.view.kernel r a.view.mem (x86Isa (X.config.cfg.cpu j) r .instruction)) :=
    thread a.current (.start (r := r) j mode rfl) trivial
  rw [x86Isa_plain o.system.runsPlainly] at start
  obtain ⟨s,u,n,⟨_,ok,_,done⟩,path⟩ := finish (X := X) (k := a.view.kernel) (fun _ _ e => e.1)
    (run j r o ⟨rfl,rfl⟩)
  let z : Boundary := ⟨u.user,{a.view with mem := n},ok.user,a.current⟩
  refine ⟨z,⟨rfl,rfl,_,.head start (path a.current),
    thread a.current (.commit (saved := s) (r := u) (d := false) ok.inUser) trivial⟩,?_⟩
  rcases done with ⟨_,step⟩ | ⟨⟨off,eq⟩,again⟩
  · exact .inl step
  · exact .inr ⟨off,show u.systemFlags.rf = true from eq ▸ rfl,again⟩

theorem Retired.trans (left : Retired X a b) (right : Retired X b c) : Retired X a c := by
  obtain ⟨k,l,_,front,commit⟩ := left
  obtain ⟨same,log,_,back,last⟩ := right
  exact ⟨same.trans k,log.trans l,_,(front.step commit).trans back,last⟩

theorem retire (j : Fin (X.config.lastCore + 1)) (insn : Instruction X a.guest post) :
    ∃ b, Retired X a b ∧ post b.guest := by
  obtain ⟨I,now,attempt⟩ := insn.cycle
  obtain ⟨b,one,done | ⟨_,on,again⟩⟩ := cycle (a := a) j (attempt _ now)
  · exact ⟨_,one,done⟩
  obtain ⟨c,two,done | ⟨off,_⟩⟩ := cycle (a := b) j (attempt _ again)
  · exact ⟨_,one.trans two,done⟩
  · exact Bool.noConfusion (off.symm.trans on)

#print axioms retire

end LeanExe.X86.Execution.SingleThread
