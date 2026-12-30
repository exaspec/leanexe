module

public import Verified.Master
public import Verified.Memory.Optimized

@[expose] public section

open Wasm LeanExe.Pipeline Verified

namespace LeanExe.Optimization.Equivalent

variable {m n : Module} (eq : Equivalent m n)
include eq

theorem initialStore {σ : Type} [Inhabited σ] :
    (m.initialStore : Store σ) = n.initialStore := by
  have size : n.funcs.length = m.funcs.length := by
    simpa only [List.length_map] using congrArg List.length eq.frames
  rw [← eq.metadata]
  unfold Wasm.Module.initialStore
  dsimp only
  rw [size]

theorem ready (tables : List (Array UInt64)) (heap : Heap) (store : Store Unit) :
    Ready m tables heap store = Ready n tables heap store := by
  rw [← eq.metadata]
  rfl

theorem master {α β : Type} [Represent α] [Represent β] {tables : List (Array UInt64)}
    {name : String} {B : α → Nat} {D : α → Prop} {R : α → β → Prop}
    (source : Master m tables name B D R) : Master n tables name B D R := by
  obtain ⟨k, exported, f, calls⟩ := source
  refine ⟨k, ?_, f, ?_⟩
  · rw [← eq.metadata] at exported
    exact exported
  intro env heap store args x hr hb sep apart domain cap
  rw [← eq.ready] at hr
  rw [← eq.within] at cap
  have run := eq.transfer (calls env heap store args x hr hb sep apart domain cap)
  simpa only [eq.ready] using run

end LeanExe.Optimization.Equivalent

namespace Verified.Memory.Artifact

open LeanExe.Optimization

variable {src dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
  (file : Artifact src dst bytes fmt)
include file

theorem master {α β : Type} [Represent α] [Represent β] {tables : List (Array UInt64)}
    {name : String} {B : α → Nat} {D : α → Prop} {R : α → β → Prop}
    (source : Master src tables name B D R) :
    ∃ m, Wasm.Encoding.decode bytes = .ok m ∧ Master m tables name B D R :=
  ⟨dst, file.decoded, file.equivalent.master source⟩

theorem initial {tables : List (Array UInt64)} {amount : Nat}
    (ready : Ready src tables (initialHeap tables) src.initialStore)
    (room : (initialHeap tables).Within (src.initialStore : Store Unit) src amount) :
    Ready dst tables (initialHeap tables) dst.initialStore ∧
      (initialHeap tables).Within (dst.initialStore : Store Unit) dst amount := by
  rw [← file.equivalent.initialStore, ← file.equivalent.ready, ← file.equivalent.within]
  exact ⟨ready, room⟩

end Verified.Memory.Artifact
