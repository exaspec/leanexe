module

public import Verified.Memory.Optimize
public import LeanExe.Pipeline.Aborts
public import Verified.StaticImplements
public import LeanExe.Encoding.RoundTrip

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

/-- The public value contract for a lookup in a protected literal pool.
Caller regions, static data and allocator state all survive unchanged. -/
theorem implementsStatic {pool : Bytes.LiteralPool} {offset : Nat}
    (tables : List (UInt64 × Array UInt64))
    (hOffset : Bytes.literalOffset pool.values p.bytes = some offset)
    (hBase : p.base = pool.base + offset) (hne : p.bytes ≠ []) :
    ImplementsStatic pool false p.output entry (fun index : UInt64 => p.bytes.value.get index)
      tables (fun _ _ _ => True)
      (fun _ heap store heap' final => heap' = heap ∧ final = store) := by
  intro host store heap params index hHeap _ hInput _ hRep _ _
  have hAt : Bytes.At store.mem (UInt64.ofNat p.base) p.bytes.value := by
    rw [hBase]
    exact (hInput.1.literal hOffset hne).1
  change params = [.i64 index] at hRep
  subst params
  apply (p.runs host store index hAt).mono
  intro final values hResult
  obtain ⟨rfl, rfl⟩ := hResult
  refine ⟨heap, hHeap, rfl, rfl, ?_, rfl, rfl⟩
  intro region hRegion _ _
  refine ⟨fun _ _ _ => rfl, hRegion, ?_⟩
  intro block hBlock
  change block ∈ ([] : List (Nat × Nat)) at hBlock
  simp at hBlock

/-- Carry the entry result to the decoded output of a successful encoding. -/
theorem encodedRuns {file : ByteArray}
    (hLocals : ∀ f ∈ p.output.funcs, f.locals.length ≤ Wasm.Encoding.Decoder.maxLocals)
    (hEncode : Wasm.Encoding.encode p.output = .ok file)
    (host : HostEnv Unit) (store : Store Unit) (index : UInt64)
    (hAt : Bytes.At store.mem (UInt64.ofNat p.base) p.bytes.value) :
    ∃ target, Wasm.Encoding.decode file = .ok target ∧
      Runs false host target entry store [.i64 index] fun final values =>
        final = store ∧ values = [.i64 (p.bytes.value.get index)] :=
  ⟨p.output, Wasm.Encoding.decode_encode p.output file hLocals hEncode, p.runs host store index hAt⟩

end Verified.Memory.Plan

namespace Verified.Memory

open Wasm

/-- A caller with only the successful module result can still recover the
matched literal and apply the static-read theorem. -/
theorem optimize_runs {m target : Module} {entry : Nat}
    (ok : optimize m entry = .ok target) :
    ∃ p : Plan m entry, target = p.output ∧
      ∀ (host : HostEnv Unit) (store : Store Unit) (index : UInt64),
        Bytes.At store.mem (UInt64.ofNat p.base) p.bytes.value →
        Runs false host target entry store [.i64 index] fun final values =>
          final = store ∧ values = [.i64 (p.bytes.value.get index)] := by
  obtain ⟨p, rfl⟩ := (lookupPass entry).sound ok
  exact ⟨p, rfl, p.runs⟩

end Verified.Memory
