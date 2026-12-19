module

public import Library.Numerics.Filters.Kalman.Compiled
public import Library.Numerics.Filters.Kalman.Soundness
public import Verified.Master

@[expose] public section
namespace Library.Numerics.Filters.Kalman
open Library.Numerics.Interval

theorem run_export :
    ({ name := "run", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The accepted result of an entire block encloses the real final state. -/
theorem kalman_master :
    Verified.Master compiled.module compiled.tables "run" compiled.run.bound
      (fun a : Float × Float × Float × Float × Array Float =>
        0 ≤ realOf a.2.1 ∧ 0 ≤ realOf a.2.2.1 ∧ 0 < realOf a.2.2.2.1)
      (fun a (s : State) =>
        let m := Model.run (realOf a.2.2.1) (realOf a.2.2.2.1)
          ⟨realOf a.1, realOf a.2.1⟩ (a.2.2.2.2.toList.map realOf)
        s.status = 0 → Contains s.mean m.mean ∧ Contains s.variance m.variance ∧
          0 ≤ m.variance) :=
  .of_trapFree (.ofA compiled.run.trapFree) nofun run_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ a _ h => run_contains a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 h.1 h.2.1 h.2.2

#print axioms kalman_master
end Library.Numerics.Filters.Kalman
