module

public import Demos.Navigation.Trace
public import Demos.Navigation.Verified
public import Verified.Master

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (realOf)

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000

theorem initial_export :
    ({ name := "initial", funcIdx := 53 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem navigate_export :
    ({ name := "navigate", funcIdx := 68 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem coordinate_export :
    ({ name := "coordinate", funcIdx := 67 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- Initialize a symmetric bracket for the supplied prior. -/
theorem initial_master :
    Verified.Master compiled.module compiled.tables "initial" compiled.initial.bound
      (fun _ => True)
      (fun a (s : Track) => s.status = 0 → Tracks s (prior a.1.val a.2.1 a.2.2)) :=
  .of_trapFree (.ofA compiled.initial.trapFree) nofun initial_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ a _ _ => initial_sound a.1.val a.2.1 a.2.2

/-- A successful navigation call preserves the exact recurrence and
certifies the gate. The prior is a saved bracket for the real state W. -/
theorem navigate_master (W : Mat 7 7) :
    Verified.Master compiled.module compiled.tables "navigate" compiled.navigate.bound
      (fun a => a.1.val.status = 0 → Tracks a.1.val W)
      (fun a (s : Track) =>
        let (_, n, dt, q, kick, r, z, g) := a
        StepSound s W (flow (realOf n) (realOf dt)) q kick r z g) :=
  .of_trapFree compiled.navigate.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    navigate_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ ⟨_,n,dt,q,kick,r,z,g⟩ _ old => navigate_sound n dt q kick r z g old

/-- Reading one coordinate from any bracket produced by this interface. -/
theorem coordinate_master (W : Mat 7 7) (i : Fin 6) :
    Verified.Master compiled.module compiled.tables "coordinate" compiled.coordinate.bound
      (fun a => Tracks a.1 W ∧ a.2 = i.val.toUInt64)
      (fun _ (v : Interval) => Encloses v (W i.castSucc 6)) :=
  .of_trapFree (.ofA compiled.coordinate.trapFree) nofun coordinate_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ ⟨s,j⟩ _ ⟨⟨lo,mid,hi,br⟩,eq⟩ => by
      change j = i.val.toUInt64 at eq
      subst j
      exact coordinate_sound s W i br lo mid hi

#print axioms initial_master
#print axioms navigate_master
#print axioms coordinate_master
end Demos.Navigation
