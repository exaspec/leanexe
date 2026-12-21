module

public import DirectX86.ImportSource
public import DirectX86.ImportTarget
public import DirectX86.InstanceCells

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {X : Setting} {s : Site}
    {x : Machine} {h : Host α} {st : Store α} {i : Nat} {args : List Value} {f : HostFn α}

theorem callbackAt.realized {n : Nat} {r : Request α} {post : Machine → Prop}
    (step : callbackAt m im X s h n r x post) : ∃ y, post y := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨y, reply⟩, k⟩ := step
  exact ⟨y, k y reply⟩

theorem importRun (built : Native.compile m = .ok im)
    (start : Start m im X s h i st args x)
    (rip : ∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off)
    (present : i < m.imports.length) (resolved : h.env.funcs[i]? = some f)
    (live : h.responsive m im X) :
    Runs X (callbackAt m im X s h 0) (replied m im X s h x (f.invoke st args))
      [⟨i, st, args⟩] x := by
  have entered := importTarget built start rip present resolved
  refine Runs.bind (xs := []) (ys := [⟨i, st, args⟩]) (of_reaches entered x.f) ?_
  rintro ⟨a, v, fp⟩ ⟨⟨dispatch, keep⟩, eq⟩
  change fp = x.f at eq
  subst fp
  refine .callback (p := replied m im X s h ⟨a, v, x.f⟩ (f.invoke st args)) ?_ ?_
  · exact ⟨s, f, rfl, rfl, rfl, Nat.le_refl _, ⟨0, Nat.le_refl _, rfl, Nat.le_refl _⟩,
      dispatch, live _ _ _ _ dispatch, fun _ r => r⟩
  · exact fun y r => .done (keep.replied r)

theorem Prepared.importArgs (start : Prepared m im i X s args st x.a x.v)
    {d : ImportDecl} (imp : m.imports[i]? = some d) : typed args d.params := by
  have present := (List.getElem?_eq_some_iff.mp imp).1
  obtain ⟨t, sig, ty, _⟩ := start.fits
  simp only [signature, present, ↓reduceIte, imp, Option.map_some, Option.some.injEq] at sig
  subst t
  exact ty

theorem correct_import (built : Native.compile m = .ok im)
    (resolved : h.resolved m) (responsive : h.responsive m im X)
    (start : Start m im X s h i st args x)
    (rip : ∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off)
    (present : i < m.imports.length) :
    CorrectAt m im X s h x i st args := by
  let d := m.imports[i]
  have imp : m.imports[i]? = some d := List.getElem?_eq_getElem present
  obtain ⟨fn, host, rule⟩ := resolved i d imp
  have ty := Prepared.importArgs (x := x) start.1 imp
  have valid := rule st args ty start.1.data.toShape start.2.2.2.1
  have native := importRun built start rip present host responsive
  have entry := begin_import (st := st) (im := im) imp host ty.length
  have interpreter (fuel : Nat) : run fuel m i st args.reverse h.env =
      Dispatch.resume d [] (fn.invoke st args) := by
    simpa only [List.append_nil] using Dispatch.import_run imp host ty.length fuel st []
  cases actual : fn.invoke st args with
  | Return vs t =>
    rw [actual] at valid native
    change typed vs.reverse d.results ∧ _ at valid
    have len : vs.length = d.results.length := by simpa using valid.1.length
    have path := import_return (im := im) (budget := s.budget.toNat) imp host ty.length len actual
    refine CorrectAt.finite entry path (out := .done vs) rfl ?_ (.of_terminal (out := .done vs) path rfl (fun _ => native.relax (Nat.zero_le _)))
    intro fuel
    right
    rw [interpreter, actual, Dispatch.resume, ← len, List.take_length, List.append_nil]
    rfl
  | Trap t msg =>
    rw [actual] at native
    have path := import_trap (im := im) (budget := s.budget.toNat) imp host ty.length actual
    refine CorrectAt.finite entry path (out := .trapped (.host msg)) rfl ?_
      (.of_terminal (out := .trapped (.host msg)) path rfl
        (fun _ => (native.relax (Nat.zero_le _)).mono (fun y ret => ⟨h.failure msg, rfl, ret⟩)))
    intro fuel
    right
    rw [interpreter, actual]
    rfl
  | Throw tag args t =>
    rw [actual] at valid
    exact False.elim valid

#print axioms importRun
#print axioms correct_import

end LeanExe.X86.Execution
