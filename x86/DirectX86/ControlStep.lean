module

public import DirectX86.ControlCost

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

open Execution

def point {α : Type} (v : View) (store : MachineStore α) (stack : List Activation)
    (params locals remainder : List Value) (calls : List CallFrame)
    (controls : List ControlFrame) (values : List Value) (code : Program) : Source α :=
  ⟨⟨.running ⟨⟨params,locals,values⟩,code,v.frame.results.length,remainder,controls,calls⟩,
    store⟩,stack⟩

def Transit (v : View) (m : Module) (cs : List ControlFrame) (vs : List Value) (prog : Program)
    (after : List ControlFrame) (values : List Value) (code : Program) : Prop :=
  ∀ {α : Type} (store : MachineStore α) stack params locals remainder calls,
    Execution.Move m v.image (point v store stack params locals remainder calls cs vs prog) []
      (point v store stack params locals remainder calls after values code)

def Crosses (v : View) (m : Module) (ret n : Nat) (ws : Words) (p : Nat)
    (cs : List ControlFrame) (vs : List Value) (prog : Program) : Prop :=
  ∃ after values code us q k,
    Transit v m cs vs prog after values code ∧
    Travel v.image n p q ws us k ∧
    (0 < k ∨ work code after < work prog cs) ∧
    (∀ i, i < v.frame.locals.length → us i = ws i) ∧
    Running v m ret us after values code q

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}
variable {pa ra : Nat} {ps rs : Stack} {yes no : Program}

variable {cs : List ControlFrame} {vs : List Value}

theorem Advances.cross (h : Advances v m ret n ws p controls values prog)
    (source : Transit v m cs vs code controls values prog) :
    Crosses v m ret n ws p cs vs code := by
  obtain ⟨us,q,k,act,keep,live⟩ := h
  exact ⟨_,_,_,us,q,k+1,source,act,.inl (Nat.succ_pos _),keep,live⟩

theorem Running.enterBlock
    (h : Running v m ret ws controls values (.block pa ra code ps rs :: prog) p) :
    Crosses v m ret n ws p controls values (.block pa ra code ps rs :: prog) := by
  refine ⟨_,_,_,ws,p,0,?_,Travel.same,.inr work.block,fun _ _ => rfl,h.block⟩
  intro α store stack params locals rest calls
  exact Execution.Move.step .block

theorem Running.enterLoop
    (h : Running v m ret ws controls values (.loop pa ra code ps rs :: prog) p) :
    Crosses v m ret n ws p controls values (.loop pa ra code ps rs :: prog) := by
  refine ⟨_,_,_,ws,p,0,?_,Travel.same,.inr work.loop,fun _ _ => rfl,h.loop⟩
  intro α store stack params locals rest calls
  exact Execution.Move.step .loop

theorem Running.enterIf
    (h : Running v m ret ws controls values (.iff pa ra yes no ps rs :: prog) p)
    (room : v.slots ≤ n) :
    Crosses v m ret n ws p controls values (.iff pa ra yes no ps rs :: prog) := by
  obtain ⟨x,vs,rfl,next⟩ := h.iff room
  apply next.cross
  intro α store stack params locals rest calls
  exact Execution.Move.step (.iff rfl)

theorem Running.jump (h : Running v m ret ws controls values (.br i::prog) p)
    (room : v.slots ≤ n) : Crosses v m ret n ws p controls values (.br i::prog) := by
  obtain ⟨_,_,_,jump,next⟩ := h.br room
  apply next.cross
  intro α store stack params locals rest calls
  exact Execution.Move.step (.br jump)

theorem Running.conditional (h : Running v m ret ws controls values (.br_if i::prog) p)
    (room : v.slots ≤ n) : Crosses v m ret n ws p controls values (.br_if i::prog) := by
  obtain ⟨x,vs,rfl,zero,nz⟩ := h.br_if room
  by_cases cond : x = 0
  · subst x
    apply (zero rfl).cross
    intro α store stack params locals rest calls
    exact Execution.Move.step .brIfZero
  · obtain ⟨_,_,_,jump,next⟩ := nz cond
    apply next.cross
    intro α store stack params locals rest calls
    exact Execution.Move.step (.brIf cond jump)

theorem Running.leave {c : ControlFrame} (h : Running v m ret ws (c::controls) values [] p) :
    Crosses v m ret n ws p (c::controls) values [] := by
  obtain ⟨_,_,ok,act,rest⟩ := h.exit (n := n)
  refine ⟨_,_,_,_,_,_,?_,act,.inr work.pop,fun _ _ => rfl,rest⟩
  intro α store stack params locals rest calls
  exact Execution.Move.step (.exitControl ok)

#print axioms Running.enterIf
#print axioms Running.jump
#print axioms Running.conditional
#print axioms Running.leave

end LeanExe.X86.Native.Interval
