module

public import DirectX86.InfoLinked
public import DirectX86.CompletedCall

@[expose] public section

namespace LeanExe.X86.Native.Object.Info
open _root_.X86 _root_.X86.Demo Execution Dispatch

variable {α : Type} {m : Wasm.Module} {im : Image} {c : Contents} {h : Host α} {z : α}
    {args : List Wasm.Value} {xs : List (Request α)} {out : Wasm.SmallStep.ObservableOutcome}
    {X : Setting} {s : Site} {x : Machine} {t : Wasm.Store α} {ty : Wasm.FuncType}
    {name : String} {i n : Nat}

theorem Program.completed (p : Program m im c)
    (exported : m.findExport name = some i) (sig : Execution.signature m i = some ty)
    (resolved : h.resolved m) (stable : h.stable X) (responsive : h.responsive m im X)
    (call : Caller m im X s h z args x)
    (types : typed args ty.params) (space : max ty.params.length ty.results.length ≤ s.count)
    (done : Completes m im h i (initial m z) args n xs t out)
    (enough : n ≤ s.budget.toNat) (room : n ≤ s.stackBytes) :
    functionIndex c.exports name.toUTF8.data.toList = some i ∧
    ∃ f, c.functions[i]? = some f ∧ im.entries[i]? = some f.entry ∧
      Runs X (callbackAt m im X s h n)
        (matchesResult m im X s h (c.enter s f x) t out) xs (c.enter s f x) := by
  obtain ⟨nameOK, f, _, atF, entry, same, params, results, exec⟩ :=
    p.invoke exported resolved stable responsive call (done.reserved room)
  cases Option.some.inj (sig.symm.trans same)
  rw [params.length_eq, results.length_eq] at space
  obtain ⟨_, start, _, sim, _⟩ := exec types space
  obtain ⟨_, _, beginAt, path, endAt, rfl⟩ := done
  cases start.unique beginAt
  exact ⟨nameOK, f, atF, entry, sim.finishAt enough _ _ _ path endAt⟩

#print axioms Program.completed

end LeanExe.X86.Native.Object.Info
