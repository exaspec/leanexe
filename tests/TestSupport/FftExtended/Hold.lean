module

public import TestSupport.FftExtended.Budget

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Library.Numerics.Fourier.Fft.Held

open Extended (prepare planned unPlanned)

def Calls (m : Module) (env : HostEnv Unit) (idx : Nat) (ptr : UInt64) (plan : Array UInt64)
    (f : Array Float → Array Float) (limit : Nat) : List (Array Float) → Heap → Store Unit → Prop
  | [], h, s => h.At s ∧ h.Owned s ptr plan ∧ h.top.toNat ≤ limit
  | xs :: rest, h, s =>
    Batch.Load m env [xs.map Float.toBits] h s fun before input ps =>
      before.top.toNat ≤ limit ∧ before.Owned input ptr plan ∧
      Runs false env m idx input (.i64 ptr :: ps).reverse fun final values =>
        ∃ last : Heap, last.At final ∧ last.top.toNat ≤ limit ∧ last.Owned final ptr plan ∧
          Represent.owned last final values.reverse (f xs) ∧
          Represent.outside final values.reverse (f xs) (block input ptr) ∧
          Calls m env idx ptr plan f limit rest last final

theorem input {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    (env : HostEnv Unit) (xs : Array UInt64) {h : Heap} {s : Store Unit}
    (ready : h.At s) (cap : s.memoryCap m 0 ≤ 65535) (space : h.Within s m (8 * xs.size + 56))
    {next : Heap → Store Unit → List Value → Prop}
    (step : ∀ a : Placed, h.NewArray s a.heap a.store a.ptr xs →
      a.heap.top.toNat ≤ h.top.toNat + 8 * xs.size + 56 → next a.heap a.store [.i64 a.ptr]) :
    Batch.Load m env [xs] h s next := by
  have size : xs.size < 536870912 := by unfold Heap.Within at space; omega
  have need : (allocSize (arrayBytes xs.size)).toNat = 8 * (xs.size + 1) := by
    rw [allocSize_arrayBytes size, arrayBytes_toNat size]
  have cap' : s.memoryCap src 0 ≤ 65535 := by rw [← eq.metadata]; exact cap
  have room : h.Within s src (48 + 8 * (xs.size + 1)) := by
    rw [eq.within]
    unfold Heap.Within at *
    omega
  rw [Batch.Load]
  apply eq.transfer
  refine (alloc_spec_runs false rt.memory32 rt.imports rt.alloc env h s (arrayBytes xs.size)
    ready (by rw [arrayBytes_toNat size]; omega) cap'
    fun _ => Heap.Within.room (by rw [need]; exact room) cap').mono ?_
  rintro final out ⟨fits, rfl, rfl⟩
  exact ⟨(place h s xs).ptr, rfl, step (place h s xs) (place_newArray ready fits size)
    (place_top fits size)⟩

/-- Borrow a plan and a signal.  The next call may reuse both the plan and the result pointer. -/
theorem invoke {src m : Module} (eq : Equivalent src m)
    {idx : Nat} {g : Array UInt64 × Array Float → Array Float}
    {B : Array UInt64 × Array Float → Nat}
    (call : ImplementsA false src idx g (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (env : HostEnv Unit) {h : Heap} {s : Store Unit} {ptr p : UInt64}
    {plan : Array UInt64} {x : Array Float} (ready : h.At s)
    (held : h.Owned s ptr plan) (arg : h.Borrowed s p (x.map Float.toBits))
    (cap : s.memoryCap m 0 ≤ 65535) (room : h.Within s m (B (plan, x))) :
    Runs false env m idx s [.i64 p, .i64 ptr] fun final vals =>
      ∃ last : Heap, last.At final ∧ last.top.toNat ≤ h.top.toNat + B (plan, x) ∧
        last.Owned final ptr plan ∧ Represent.owned last final vals.reverse (g (plan, x)) ∧
        Represent.outside final vals.reverse (g (plan, x)) (block s ptr) ∧
        final.memoryCaps = s.memoryCaps := by
  have args : Represent.borrowed h s [.i64 ptr, .i64 p] (plan, x) :=
    ⟨[.i64 ptr], [.i64 p], rfl, ⟨ptr, rfl, held.borrowed⟩, ⟨p, rfl, arg⟩⟩
  refine (eq.heapEntry call env _ _ _ _ ready ((eq.within _ _ _).mpr room) args Separate.nil cap).mono ?_
  rintro final vals ⟨last, done, result, caps, frame, growth⟩
  obtain ⟨bytes, region, apart⟩ := frame _ held.region (by simp [block]) Apart.nil
  exact ⟨last, done, growth, (held.keepIn done bytes region).1, result, apart, caps⟩

theorem calls {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    {idx : Nat} {g : Array UInt64 × Array Float → Array Float}
    {B : Array UInt64 × Array Float → Nat}
    (call : ImplementsA false src idx g (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (env : HostEnv Unit) (ptr : UInt64) (plan : Array UInt64)
    (f : Array Float → Array Float) (limit cost : Nat)
    (signals : List (Array Float)) {h : Heap} {s : Store Unit}
    (ready : h.At s) (held : h.Owned s ptr plan) (cap : s.memoryCap m 0 ≤ 65535)
    (room : limit ≤ 65536 * s.memoryCap m 0)
    (size : h.top.toNat + signals.length * cost ≤ limit)
    (spec : ∀ x ∈ signals, g (plan,x) = f x ∧ 8 * x.size + 56 + B (plan,x) ≤ cost) :
    Calls m env idx ptr plan f limit signals h s := by
  induction signals generalizing h s with
  | nil => exact ⟨ready, held, by simpa using size⟩
  | cons x rest ih =>
    rw [List.length_cons, Nat.succ_mul] at size
    obtain ⟨value, bound⟩ := spec x (by simp)
    rw [Calls]
    apply input eq rt env _ ready cap (by unfold Heap.Within; rw [Array.size_map]; omega)
    intro a loaded top
    rw [Array.size_map] at top
    have owned := (loaded.ownedKeep _ _ held).1
    have fits : a.heap.Within a.store m (B (plan, x)) := by
      unfold Heap.Within
      rw [memoryCap_congr loaded.caps]
      omega
    have cap' := memoryCap_le_of_caps loaded.caps cap
    refine ⟨by omega, owned, (invoke eq call env loaded.at_ owned
      (x := x) loaded.owned.borrowed cap' fits).mono ?_⟩
    rintro final vals ⟨last, done, growth, keep, result, apart, caps⟩
    rw [value] at result apart
    exact ⟨last, done, by omega, keep, result, apart,
      ih done keep (memoryCap_le_of_caps caps cap')
        (by rw [memoryCap_congr (caps.trans loaded.caps)]; exact room) (by omega)
        fun y hy => spec y (List.mem_cons_of_mem _ hy)⟩

#print axioms invoke
#print axioms calls

end Library.Numerics.Fourier.Fft.Held
