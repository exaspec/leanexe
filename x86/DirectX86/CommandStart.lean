module

public import DirectX86.CommandProof
public import DirectX86.InfoLinked
public import DirectX86.DepthLimit
public import DirectX86.GuestSteps
public import Verified.Wasi.HostSpec

@[expose] public section

namespace LeanExe.X86.Command
open _root_.X86.Demo Execution Native.Object.Info Link

structure Guest (m : Wasm.Module) (o e : Disk) (i : Nat) : Prop where
  program : Linked m o e
  interface : Wired m o e i
  signature : Execution.signature m i = some ⟨[],[]⟩

theorem Guest.start {m : Wasm.Module} {o e : Disk} {i : Nat} (g : Guest m o e i)
    {α : Type} {X : Setting} {s : Execution.Site} {x : Machine} {h : Host α} {z : α}
    (resolved : h.resolved m) (stable : h.stable X)
    (responsive : h.responsive m (linkedImage o e) X)
    (call : Caller m (linkedImage o e) X s h z [] x)
    (reserved : Reserved m (linkedImage o e) s h.env i (initial m z) []) :
    let im := linkedImage o e
    ∃ pos data c f a, locate o e .code = some pos ∧ locate o e .info = some data ∧
      im.code.data.toList = e.bytes pos (o.length 1) ∧
      read.run (e.bytes data (o.length 2)) = .ok (c, []) ∧
      functionIndex c.exports "_start".toUTF8.data.toList = some i ∧
      c.functions[i]? = some f ∧ im.entries[i]? = some f.entry ∧
      beginCall m im h.env i (initial m z) [] a ∧
      (∀ fuel, Corresponds m im a (Wasm.run fuel m i (initial m z) [] h.env)) ∧
      Simulation m im X s h (c.enter s f x) a ∧
      Behavior m im X s h (c.enter s f x) a i (initial m z) [] := by
  obtain ⟨pos,data,c,textAt,infoAt,text,parsed,p⟩ := g.program
  obtain ⟨found,f,_,row,entry,sig,params,results,exec⟩ :=
    p.invoke g.interface.2.1 resolved stable responsive call reserved
  cases Option.some.inj (g.signature.symm.trans sig)
  have room : max f.params.length f.results.length ≤ s.count := by
    rw [← params.length_eq, ← results.length_eq]
    exact Nat.zero_le _
  obtain ⟨a,run⟩ := exec trivial room
  exact ⟨pos,data,c,f,a,textAt,infoAt,text,parsed,found,row,entry,run⟩

#print axioms Guest.start

open Verified.Wasi (exitTrap)

variable {α : Type} {m : Wasm.Module} {o e : Disk} {i n : Nat}
    {X : Setting} {s : Execution.Site} {x : Machine} {h : Host α} {z : α}

theorem exit_reported {why : Wasm.SmallStep.TrapReason} {rc : UInt32}
    (message : why.message = exitTrap) (recorded : reported h why = some rc) :
    why = .host exitTrap ∧ rc = h.failure exitTrap := by
  cases why <;> simp [reported] at recorded
  all_goals simp [Wasm.SmallStep.TrapReason.message, exitTrap] at message
  subst_vars
  exact ⟨rfl,rfl⟩

structure Invocation (m : Wasm.Module) (o e : Disk) (n : Nat) (X : Setting)
    (s : Execution.Site) (h : Host α) (z : α) (x : Machine) : Prop where
  resolved : h.resolved m
  stable : h.stable X
  responsive : h.responsive m (linkedImage o e) X
  caller : Caller m (linkedImage o e) X s h z [] x
  paid : n ≤ s.budget.toNat
  room : n ≤ s.stackBytes

def Trapped (m : Wasm.Module) (o e : Disk) (i n : Nat) (X : Setting) (s : Execution.Site)
    (h : Host α) (z : α) (x : Machine) (final : Wasm.Store α)
    (why : Wasm.SmallStep.TrapReason) (rc : UInt32) : Prop :=
  let im := linkedImage o e
  ∃ data c f xs, locate o e .info = some data ∧
    read.run (e.bytes data (o.length 2)) = .ok (c, []) ∧
    functionIndex c.exports "_start".toUTF8.data.toList = some i ∧
    c.functions[i]? = some f ∧ im.entries[i]? = some f.entry ∧
    Completes m im h i (initial m z) [] n xs final (.trapped why) ∧
    Runs X (callbackAt m im X s h n)
      (Returned m im X s h (c.enter s f x) final rc []) xs (c.enter s f x)

theorem Guest.trap (g : Guest m o e i) (bound : Depth.Limit m (linkedImage o e) i n)
    (invocation : Invocation m o e n X s h z x)
    {fuel : Nat} {final : Wasm.Store α} {msg : String}
    (ended : Wasm.run fuel m i (initial m z) [] h.env = .Trap final msg) :
    ∃ why rc, why.message = msg ∧ reported h why = some rc ∧
      Trapped m o e i n X s h z x final why rc := by
  obtain ⟨resolved,stable,responsive,call,paid,room⟩ := invocation
  have reserved : Reserved m (linkedImage o e) s h.env i (initial m z) [] :=
    fun _ start _ _ path => Nat.le_trans (bound resolved.length start _ _ _ path) room
  obtain ⟨_,data,c,f,a,_,pos,_,info,name,row,off,start,matchRun,sim,_⟩ :=
    g.start resolved stable responsive call reserved
  have known := matchRun fuel
  rw [ended] at known
  obtain ⟨_,xs,last,out,path,term,eq⟩ := known.resolve_left (by simp)
  cases out with
  | done => cases eq
  | trapped why =>
    obtain ⟨rfl,message⟩ := Wasm.Result.Trap.inj eq
    have fit := (bound resolved.length start).take path
    have run := sim.finishAt paid _ _ _ fit term
    obtain ⟨_,rc,hit,_⟩ := SingleThread.result run
    refine ⟨why,rc,message,hit,data,c,f,xs,pos,info,name,row,off,⟨a,last,start,fit,term,rfl⟩,?_⟩
    apply run.mono
    rintro y ⟨code,reportedEq,returned⟩
    cases Option.some.inj (hit.symm.trans reportedEq)
    exact returned

theorem Guest.exit (g : Guest m o e i) (bound : Depth.Limit m (linkedImage o e) i n)
    (invocation : Invocation m o e n X s h z x)
    {fuel : Nat} {final : Wasm.Store α}
    (ended : Wasm.run fuel m i (initial m z) [] h.env = .Trap final exitTrap) :
    Trapped m o e i n X s h z x final (.host exitTrap) (h.failure exitTrap) := by
  obtain ⟨why,rc,message,hit,run⟩ := g.trap bound invocation ended
  obtain ⟨rfl,rfl⟩ := exit_reported message hit
  exact run

#print axioms Guest.trap
#print axioms Guest.exit

end LeanExe.X86.Command
