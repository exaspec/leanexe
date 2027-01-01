module

public import DirectX86.MasterLookup
public import DirectX86.ClosedRun
public import DirectX86.GuestPath

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open _root_.X86.Demo Wasm Execution

variable {m : Wasm.Module} {im : Image} {c : Contents} {name : String} {i : Nat}
  {ty : FuncType} {args : List Value} {P : Store Unit → List Value → Prop}

def ClosedRun (X : Setting) (x y : Machine) (post : Machine → Prop) :=
  Execution.Runs X (fun (_ : Request Unit) _ _ => False) post [] y ∧
  ∀ a : SingleThread.Boundary, a.guest = x →
    ∃ b c : SingleThread.Boundary, b.guest = y ∧
      (SingleThread.quiet X).Reachable b.process c.process ∧
      c.view.kernel = a.view.kernel ∧ c.view.trace = a.view.trace ∧ post c.guest

theorem ClosedRun.of_install {X : Setting} {s : Site} {x : Machine} {f : Function}
    {post : Machine → Prop} (p : Program m im c) (call : Caller m im X s Host.empty () args x)
    (run : Execution.Runs X (fun (_ : Request Unit) _ _ => False) post [] (c.enter s f x)) :
    ClosedRun X x (c.enter s f x) post := by
  refine ⟨run,?_⟩
  rintro a rfl
  have changes := (p.desc.install p.fits call.placed call.fresh).1
  let b := a.resume (c.enter s f a.guest) (by
    change _root_.X86.User.Linux.switchTo 0 (c.install s.instancePtr s.budget a.guest.v).kernel =
      (c.install s.instancePtr s.budget a.guest.v).kernel
    rw [changes.kernel]
    exact a.current)
  obtain ⟨d,path,ker,log,ok⟩ := SingleThread.silent (a := b) run
  exact ⟨b,d,rfl,path,ker.trans changes.kernel,log.trans changes.trace,ok⟩

#print axioms ClosedRun.of_install

theorem Program.verified (p : Program m im c) (closed : m.imports = [])
    (present : (⟨name,i⟩ : Wasm.Export) ∈ m.exports)
    (sig : Execution.signature m i = some ty) (types : typed args ty.params)
    (source : Wasm.Runs false Host.empty.env m i (initial m ()) args.reverse P) :
    functionIndex c.exports name.toUTF8.data.toList = some i ∧
    ∃ f n t vs, c.functions[i]? = some f ∧ im.entries[i]? = some f.entry ∧ P t vs ∧
      Direct m im i f.entry (initial m ()) args n t vs ∧
      ∀ {X : Setting} {s : Site} {x : Machine},
        Caller m im X s Host.empty () args x → max ty.params.length ty.results.length ≤ s.count →
        (n ≤ s.budget.toNat → n ≤ s.stackBytes →
          ClosedRun X x (c.enter s f x)
            (Returned m im X s Host.empty (c.enter s f x) t 0 vs.reverse)) ∧
        (s.budget.toNat < charge m im i →
          ClosedRun X x (c.enter s f x)
            (Returned m im X s Host.empty (c.enter s f x) (initial m ()) 4 [])) := by
  obtain ⟨found,fn,f,hit,row,abi⟩ := p.lookup closed present
  have tp : typed args fn.params := by
    have same := sig
    simp [Execution.signature,closed,hit] at same
    subst ty
    exact types
  obtain ⟨n,t,vs,post,run⟩ := Implements.direct p.body p.scalarValid closed hit abi.1 tp
    (p.desc.shape p.valid p.fits ()) source
  refine ⟨found,f,n,t,vs,row,abi.1,post,run,?_⟩
  intro X s x call space
  obtain ⟨ps,rs,native,params,results⟩ := abi.2
  cases Option.some.inj (sig.symm.trans (Native.Interval.signature_of_native native).1)
  rw [params.length_eq,results.length_eq] at space
  have start := p.desc.start p.valid p.fits abi ⟨_,sig,types⟩ space Host.empty_stable call
  constructor
  · intro enough room
    have path := run.2 start rfl (le_trans (Nat.min_le_left ..) room)
    rw [ite_eq_left enough] at path
    exact ClosedRun.of_install p call path
  · intro short
    exact ClosedRun.of_install p call (Implements.reject p.body (Host.resolved_of_empty closed)
      Host.empty_stable (Host.responsive_of_empty closed) start abi.1 rfl short)

#print axioms Program.verified

end LeanExe.X86.Native.Object.Info
