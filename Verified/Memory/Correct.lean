module

public import Verified.Memory.Optimize
public import LeanExe.Pipeline.Aborts

@[expose] public section

namespace Verified.Memory.Plan

open Wasm

variable {m : Module} {entry : Nat} (p : Plan m entry)

theorem function : p.output.funcs[entry]? = some (replacement entry p.base p.bytes) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp p.source
  exact List.getElem?_set_self (l := m.funcs) (a := replacement entry p.base p.bytes) hi

theorem other {i : Nat} (hne : entry ≠ i) : p.output.funcs[i]? = m.funcs[i]? :=
  List.getElem?_set_ne (l := m.funcs) (a := replacement entry p.base p.bytes) hne

theorem outputRuntime : Runtime p.output := by
  have h := p.user
  exact ⟨p.runtime.imports, p.runtime.memory32,
    (p.other (i := 0) (by omega)).trans p.runtime.alloc,
    (p.other (i := 1) (by omega)).trans p.runtime.release⟩

/-- An entry theorem for the new module. Given the static bytes at call time,
every sufficiently fueled run returns the lookup result with the entire store
unchanged. In particular there is no free-space premise. -/
theorem runs (host : HostEnv Unit) (store : Store Unit) (index : UInt64)
    (hAt : Bytes.At store.mem (UInt64.ofNat p.base) p.bytes.value) :
    Runs false host p.output entry store [.i64 index] fun final values =>
      final = store ∧ values = [.i64 (p.bytes.value.get index)] := by
  have hImports := p.outputRuntime.imports
  apply Runs.of_wp_entry_for (f := replacement entry p.base p.bytes)
    (by rw [hImports, List.length_nil, Nat.sub_zero]; exact p.function)
    (hImp := by simp [hImports])
  rw [← List.append_nil (replacement entry p.base p.bytes).body]
  refine p.wp_body (index := index) hAt rfl ?_
  exact wp_nil.mpr ⟨rfl, rfl⟩

end Verified.Memory.Plan
