module

public import DirectX86.FuelDivergence

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a : Source α}
    {X : _root_.X86.Demo.Setting} {s : Site} {h : Host α} {x : Machine} {i : Nat}
    {st : Store α} {args : List Value}

/-- Outcome of one call with a fixed stack budget. -/
inductive Behavior (m : Module) (im : Native.Image) (X : _root_.X86.Demo.Setting)
    (s : Site) (h : Host α) (x : Machine) (a : Source α) : Prop
  | finish {xs last out} (path : Prefix m im s.budget.toNat a xs last)
      (endAt : terminal last out)
      (native : Runs X (callback m im X s h)
        (matchesResult m im X s h x last.config.store.wasm out) xs x)
  | exhaust {xs store} (path : Stopped m im s.budget.toNat a xs store)
      (native : Runs X (callback m im X s h) (Returned m im X s h x store 4 []) xs x)
  | diverge {path trace} (inf : Infinite m im s.budget.toNat a path trace)
      (native : Continues X (callback m im X s h) x trace)

theorem Simulation.infinite (sim : Simulation m im X s h x a)
    {path : Nat → Source α} {trace : Nat → List (Request α)}
    (inf : Diverges m im a path trace) :
    (Infinite m im s.budget.toNat a path trace ∧ Continues X (callback m im X s h) x trace) ∨
    ∃ i, FirstOver path s.budget.toNat i ∧
      Stopped m im s.budget.toNat a (interval trace 0 i) (path i).config.store.wasm ∧
      Runs X (callback m im X s h) (Returned m im X s h x (path i).config.store.wasm 4 [])
        (interval trace 0 i) x := by
  rcases inf.budget s.budget.toNat with fits | ⟨i, first, halt⟩
  · exact .inl ⟨fits, sim.diverge _ _ fits⟩
  · exact .inr ⟨i, first, halt, sim.exhaust _ _ halt⟩

theorem Start.divergence_iff (start : Start m im X s h i st args x)
    (v : Encoding.Spec.Validity.Module m) (resolved : h.resolved m)
    (entry : beginCall m im h.env i st args a)
    (fuel : ∀ n, Corresponds m im a (Wasm.run n m i st args.reverse h.env)) :
    (∀ n, Wasm.run n m i st args.reverse h.env = .OutOfFuel) ↔
      ∃ path trace, Diverges m im a path trace := by
  refine ⟨start.diverges v resolved entry, ?_⟩
  rintro ⟨_, _, inf⟩ n
  exact inf.fuel (fuel n)

theorem Simulation.total (sim : Simulation m im X s h x a)
    (start : Start m im X s h i st args x) (v : Encoding.Spec.Validity.Module m)
    (resolved : h.resolved m) (entry : beginCall m im h.env i st args a)
    (fuel : ∀ n, Corresponds m im a (Wasm.run n m i st args.reverse h.env)) :
    Behavior m im X s h x a := by
  by_cases conclusive : ∃ n, Wasm.run n m i st args.reverse h.env ≠ .OutOfFuel
  · obtain ⟨n, known⟩ := conclusive
    obtain ⟨_, _, _, _, path, term, _⟩ := (fuel n).resolve_left known
    rcases path.cut s.budget.toNat with fits | ⟨_, _, _, halt⟩
    · exact .finish fits term (sim.finish _ _ _ fits term)
    · exact .exhaust halt (sim.exhaust _ _ halt)
  obtain ⟨_, _, inf⟩ := start.diverges v resolved entry
    (fun n => Classical.byContradiction fun ne => conclusive ⟨n, ne⟩)
  rcases sim.infinite inf with ⟨fits, native⟩ | ⟨_, _, halt, native⟩
  · exact .diverge fits native
  · exact .exhaust halt native

theorem Implements.total (all : Implements m im) (v : Encoding.Spec.Validity.Module m)
    (resolved : h.resolved m) (stable : h.stable X) (responsive : h.responsive m im X)
    (start : Start m im X s h i st args x)
    (rip : ∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off)
    (reserved : Reserved m im s h.env i st args) :
    ∃ a, beginCall m im h.env i st args a ∧
      (∀ n, Corresponds m im a (Wasm.run n m i st args.reverse h.env)) ∧
      Simulation m im X s h x a ∧ Behavior m im X s h x a := by
  obtain ⟨a, entry, fuel, sim⟩ := all h X s x i st args resolved stable responsive start rip reserved
  exact ⟨a, entry, fuel, sim, sim.total start v resolved entry fuel⟩

#print axioms Start.divergence_iff
#print axioms Simulation.infinite
#print axioms Implements.total

end LeanExe.X86.Execution
