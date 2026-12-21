module

public import DirectX86.ClosedCall
public import LeanExe.Pipeline.Aborts

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep _root_.X86.Demo

variable {m : Module} {im : Native.Image} {fn : Function} {i entry n : Nat}
    {st t : Store Unit} {args vs : List Value}

def Direct (m : Module) (im : Native.Image) (i entry : Nat) (st : Store Unit)
    (args : List Value) (n : Nat) (t : Store Unit) (vs : List Value) : Prop :=
  Peak m im Host.empty i st args n [] t (.done vs) ∧
    ∀ {X : Setting} {s : Site} {x : Machine},
      Start m im X s Host.empty i st args x → x.a.rip = Dispatch.pc s.code entry →
      min n s.budget.toNat ≤ s.stackBytes →
      if n ≤ s.budget.toNat then
        Runs X (fun (_ : Request Unit) _ _ => False) (Returned m im X s Host.empty x t 0 vs.reverse) [] x
      else
        ∃ a u, beginCall m im Host.empty.env i st args a ∧ Stopped m im s.budget.toNat a [] u ∧
          Runs X (fun (_ : Request Unit) _ _ => False) (Returned m im X s Host.empty x u 4 []) [] x

theorem Peak.direct (p : Peak m im Host.empty i st args n [] t (.done vs))
    (closed : m.imports = []) (all : Implements m im) (off : im.entries[i]? = some entry) :
    Direct m im i entry st args n t vs := by
  refine ⟨p, ?_⟩
  intro X s x start pc room
  have run := p.run all (Host.resolved_of_empty closed) Host.empty_stable
    (Host.responsive_of_empty closed) start ⟨entry,off,pc⟩ room
  by_cases paid : n ≤ s.budget.toNat
  · rw [ite_eq_left paid] at run ⊢
    exact run.silent
  rw [ite_eq_right paid] at run ⊢
  obtain ⟨a,ys,u,init,pre,stop,exhausted⟩ := run
  have nil : ys = [] := by simpa using pre
  subst ys
  exact ⟨a,u,init,stop,exhausted.silent⟩

theorem Implements.direct (all : Implements m im) (v : Encoding.Spec.Validity.Module m)
    (closed : m.imports = []) (hit : m.funcs[i]? = some fn)
    (off : im.entries[i]? = some entry) (types : typed args fn.params) (shape : Shape m st)
    {P : Store Unit → List Value → Prop}
    (source : Wasm.Runs false Host.empty.env m i st args.reverse P) :
    ∃ n t vs, P t vs ∧ Direct m im i entry st args n t vs := by
  obtain ⟨k,eval⟩ := source.terminatesWith
  obtain ⟨vs,t,succ,post⟩ := eval k (Nat.le_refl _)
  obtain ⟨n,p⟩ := Peak.of_success (im := im) (h := Host.empty) v closed hit types shape trivial succ
  exact ⟨n,t,vs,post,p.direct closed all off⟩

#print axioms Implements.direct

end LeanExe.X86.Execution
