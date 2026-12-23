module

public import DirectX86.FirstStop
public import DirectX86.SourceValid

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b : Source α}
    {n : Nat} {xs : List (Request α)} {out : ObservableOutcome}
    {path : Nat → Source α} {trace : Nat → List (Request α)}

theorem Diverges.locate (inf : Diverges m im a path trace)
    (p : Prefix m im n a xs b) :
    ∃ i, b = path i ∧ xs = interval trace 0 i := by
  suffices ∀ i, a = path i → ∃ k, b = path (i+k) ∧ xs = interval trace i k by
    simpa using this 0 inf.1.symm
  obtain ⟨-, moves⟩ := inf
  induction p with
  | nil => exact fun _ eq => ⟨0, eq, rfl⟩
  | cons _ move _ ih =>
    intro i atStep
    rw [atStep] at move
    obtain ⟨rfl, next⟩ := move.unique (moves i)
    obtain ⟨k, last, steps⟩ := ih (i+1) next
    refine ⟨k+1, ?_, ?_⟩
    · rwa [show i+(k+1) = i+1+k by omega]
    · rw [interval.cons, steps]

theorem Diverges.covered {s : Site} (inf : Diverges m im a path trace)
    (room : ∀ i, (path i).charges.sum ≤ s.budget.toNat → (path i).charges.sum ≤ s.stackBytes) :
    Covered m im s a := by
  intro xs b prefixRun
  obtain ⟨i, rfl, _⟩ := inf.locate prefixRun
  exact room i prefixRun.fits

theorem Diverges.no_terminal (inf : Diverges m im a path trace)
    (p : Prefix m im n a xs b) (endAt : terminal b out) : False := by
  obtain ⟨i, rfl, _⟩ := inf.locate p
  exact endAt.noMove (inf.2 i)

theorem Diverges.fuel (inf : Diverges m im a path trace) {r : Result α}
    (corresponds : Corresponds m im a r) : r = .OutOfFuel := by
  rcases corresponds with done | ⟨_, _, _, _, p, term, _⟩
  · exact done
  exact False.elim (inf.no_terminal p term)

theorem Fuel.Advances.diverges (adv : ∀ n, Fuel.Advances a.config n) (m : Module)
    (im : Native.Image) : ∃ path trace, Diverges m im a path trace := by
  let S := { b : Source α // ∀ n, Fuel.Advances b.config n }
  have step (s : S) : ∃ p : List (Request α) × S, Move m im s.val p.1 p.2.val := by
    obtain ⟨b, ks, steps, le, _⟩ := s.property 1
    cases steps with
    | refl => simp at le
    | @cons _ k y _ _ act _ =>
      have more : ∀ n, Fuel.Advances y n := fun n => (s.property (n+1)).next act
      exact ⟨⟨_, ⟨⟨y, live m im s.val.frames k⟩, more⟩⟩, .step act⟩
  let advance (s : S) := Classical.choose (step s)
  let seq : Nat → S := Nat.rec ⟨a, adv⟩ fun _ s => (advance s).2
  exact ⟨fun i => (seq i).val, fun i => (advance (seq i)).1, rfl,
    fun i => Classical.choose_spec (step (seq i))⟩

variable {X : _root_.X86.Demo.Setting} {s : Site} {h : Host α} {x : Machine} {i : Nat}
    {st : Store α} {args : List Value}

theorem Start.advances (start : Start m im X s h i st args x)
    (v : Encoding.Spec.Validity.Module m) (resolved : h.resolved m)
    (entry : beginCall m im h.env i st args a)
    (fuel : run n m i st args.reverse h.env = .OutOfFuel) :
    Fuel.Advances a.config n := by
  by_cases imp : i < m.imports.length
  · have decl := List.getElem?_eq_getElem imp
    obtain ⟨f, host, _⟩ := resolved _ _ decl
    have len := (Prepared.importArgs (x := x) start.1 decl).length
    have done := Dispatch.import_run decl host len n st []
    rw [List.append_nil, fuel] at done
    cases answer : f.invoke st args <;> rw [answer] at done <;> contradiction
  obtain ⟨j, fn, rfl, hit, ty, _⟩ := Prepared.defined (x := x) start.1 (Nat.le_of_not_gt imp)
  have eq := entry.unique (begin_defined (h := h) hit ty)
  subst a
  let env : Fuel.Env α := ⟨m, h, v, resolved⟩
  have result := Fuel.ValidOps.result (Fuel.validOps env n) (im := im) hit
    ⟨start.1.data.toShape, start.2.2.2.1⟩ ty
  change Fuel.Settled m im _ n (run n m (m.imports.length+j) st args.reverse h.env) at result
  rw [fuel] at result
  rcases result with ⟨_, more⟩ | ⟨_, _, _, out, _, _, eq⟩
  · exact more
  cases out <;> contradiction

theorem Start.diverges (start : Start m im X s h i st args x)
    (v : Encoding.Spec.Validity.Module m) (resolved : h.resolved m)
    (entry : beginCall m im h.env i st args a)
    (fuel : ∀ n, run n m i st args.reverse h.env = .OutOfFuel) :
    ∃ path trace, Diverges m im a path trace :=
  Fuel.Advances.diverges (fun n => start.advances v resolved entry (fuel n)) m im

#print axioms Diverges.covered
#print axioms Start.diverges

end LeanExe.X86.Execution
