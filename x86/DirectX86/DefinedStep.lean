module

public import DirectX86.EntryRule
public import DirectX86.ImportedStep

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

theorem Callers.defined (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (entries : Entries g) (found : e.m.funcs[j]? = some fn)
    (site : calling c st (e.m.imports.length+j) args {l with values := rest} prog cs child
      (Encoding.Spec.signature fn) y)
    (types : typed args fn.params) (parts : l.values = args.reverse ++ rest) :
    Next g (active c st l (.call (e.m.imports.length+j)::prog) cs calls stack)
      (work (.call (e.m.imports.length+j)::prog) cs) y := by
  unfold calling at site
  refine Next.byMove (definedMove found types parts) ?_ ?_
  · intro fits space
    refine segment_after site ?_
    rintro r w ⟨entry,back⟩
    rw [code.image] at entry
    have nested := Callers.push code trail back
    exact (entries found types nested entry (nested.space.mp fits) (nested.available space)).silent
  · intro low
    refine Execution.Runs.bind (xs := []) (ys := []) (of_reaches site y.f) ?_
    rintro ⟨r,w,f⟩ ⟨⟨entry,back⟩,eq⟩
    change f = y.f at eq
    subst f
    rw [code.image] at entry
    have nested := Callers.push code trail back
    exact nested.reject found entry (Nat.lt_of_not_ge fun ok =>
      Nat.not_le_of_lt low (nested.space.mpr ok))

theorem Callers.call (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (act : Visit c st l (.call i::prog) cs y) (entries : Entries g) :
    Next g (active c st l (.call i::prog) cs calls stack) (work (.call i::prog) cs) y := by
  obtain ⟨ty,args,rest,child,sig,types,parts,site⟩ := act.call code.gen
  unfold Execution.signature at sig
  split at sig
  · obtain ⟨decl,hit,rfl⟩ := Option.map_eq_some_iff.mp sig
    exact trail.imported code hit site act.good types parts
  · rename_i inside
    obtain ⟨fn,found,rfl⟩ := Option.map_eq_some_iff.mp sig
    generalize eq : i - e.m.imports.length = j at found
    have idx : i = e.m.imports.length+j := by omega
    subst i
    exact trail.defined code entries found site types parts

#print axioms Callers.defined
#print axioms Callers.call

end LeanExe.X86.Execution.Sim
