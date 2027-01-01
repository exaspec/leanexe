module

public import TestSupport.Numerical.Fuel
public import Verified.Memory.Optimized

@[expose] public section

open Wasm LeanExe.Pipeline LeanExe.Optimization

namespace Performance

variable {α β : Type} [Represent α] [Represent β]

/-- Both generated guarantees with the budget stated in terms of the input. -/
structure Entry (m : Module) (idx : Nat) (f : α → β) (budget : α → Nat) : Prop where
  implements : ImplementsA true m idx f (fun _ _ _ => True) (fun _ _ _ _ _ => True)
  trapFree : ImplementsA false m idx f (fun x h s => h.Within s m (budget x))
    (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + budget x)

namespace Entry

variable {src m other : Module} {idx : Nat} {f g : α → β} {cost budget : α → Nat}

theorem transfer (eq : Equivalent src m) (entry : Entry src idx f cost)
    (same : f = g) (bound : cost = budget) : Entry m idx g budget := by
  subst g budget
  refine ⟨eq.heapEntry entry.implements, ?_⟩
  have transfer := eq.heapEntry entry.trapFree
  simpa only [eq.within] using transfer

def Joint {aborts : Bool} {env : HostEnv Unit} {st : Store Unit} {args : List Value}
    {post : Store Unit → List Value → Prop}
    (a : Runs aborts env m idx st args post) (b : Runs aborts env other idx st args post) : Prop :=
  ∀ fuel ≥ max (Fuel.required a) (Fuel.required b),
    Fuel.Allowed aborts post (run fuel m idx st args env) ∧
    Fuel.Allowed aborts post (run fuel other idx st args env)

theorem together (a : Entry m idx f budget) (b : Entry other idx f budget)
    (env : HostEnv Unit) (st : Store Unit) (h : Heap) (ps : List Value) (x : α)
    (ready : h.At st) (rep : Represent.borrowed h st ps x)
    (apart : Separate st (Represent.moves st ps x) (Represent.reads st ps x))
    (cap : st.memoryCap m 0 ≤ 65535) (same : st.memoryCap m 0 = st.memoryCap other 0) :
    Joint (a.implements env st h ps x ready trivial rep apart cap)
      (b.implements env st h ps x ready trivial rep apart (same ▸ cap)) ∧
    ∀ room : h.Within st m (budget x),
      Joint (a.trapFree env st h ps x ready room rep apart cap)
        (b.trapFree env st h ps x ready (by simpa only [Heap.Within, ← same] using room)
          rep apart (same ▸ cap)) :=
  ⟨fun _ ge => Fuel.both _ _ ge, fun _ _ ge => Fuel.both _ _ ge⟩

#print axioms transfer
#print axioms together

end Entry

end Performance
