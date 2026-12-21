module

public import DirectX86.ReentryReturn
public import DirectX86.CompletedCall

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

open _root_.X86 _root_.X86.Demo
variable {α : Type} {m : Module} {im : Native.Image} {h : Host α} {st t : Store α}
    {args vs : List Value} {xs : List (Request α)} {out : ObservableOutcome}
    {s : Site} {x : Machine} {X : Setting} {i j n off : Nat} {ty : FuncType}

theorem Reentry.call (r : Reentry s)
    (start : Start m im X s h i st args x) (all : Implements m im)
    (resolved : h.resolved m) (stable : h.stable X) (responsive : h.responsive m im X)
    (entry : im.entries[j]? = some off) (sig : signature m j = some ty)
    (types : typed vs ty.params) (space : max ty.params.length ty.results.length ≤ r.count)
    (done : Completes m im h j st vs n xs t out)
    (enough : n ≤ s.budget.toNat) (room : n ≤ r.site.stackBytes) :
    let y := r.enter x off vs
    Kept m X r.site h x.v y.v ∧
    Runs X (callbackAt m im X r.site h n) (matchesResult m im X r.site h y t out) xs y := by
  obtain ⟨ready, setup⟩ := r.beginCall (off := off) start stable sig types space
  exact ⟨setup, done.runs all resolved stable responsive ready ⟨off, entry, rfl⟩ enough room⟩

theorem Runs.one {r : Request α} {p : Machine → Prop}
    {first second : Request α → Machine → (Machine → Prop) → Prop}
    (run : Runs X first p [r] x) (lift : ∀ y q, first r y q → second r y q) :
    Runs X second p [r] x := by
  generalize eq : [r] = xs at run
  induction run with
  | done => contradiction
  | compute step _ ih => exact .compute step (fun _ h => ih _ h eq)
  | callback call k _ =>
    cases eq
    exact .callback (lift _ _ call) fun _ h => (k _ h).silent

#print axioms Reentry.call
#print axioms Runs.one

end LeanExe.X86.Execution
