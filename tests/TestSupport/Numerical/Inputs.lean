module

public import TestSupport.Numerical.Batches

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays

namespace Batch.Resident

theorem keep {h h' : Heap} {s s' : Store Unit} {fresh : List (Nat × Nat)}
    (frame : h.Keeps s [] h' s' fresh) (ready : h'.At s') {xs : Arrays} {ps : List Value}
    (data : placed h s xs ps) : placed h' s' xs ps := by
  induction xs generalizing ps with
  | nil => exact data
  | cons a xs ih =>
    rw [placed] at data ⊢
    obtain ⟨p, rest, rfl, hp, more⟩ := data
    exact ⟨p, rest, rfl, (frame.borrowed ready hp (by simp)).1, ih more⟩

def Calls {β : Type} [Represent β] (env : HostEnv Unit) (m : Module) (idx : Nat)
    (xs : Arrays) (ps tail : List Value) (y : β) (bound : Nat) :
    Nat → Heap → Store Unit → Prop
  | 0, h, s => h.At s ∧ placed h s xs ps ∧ h.top.toNat ≤ bound
  | n+1, h, s =>
    h.At s ∧ placed h s xs ps ∧ h.top.toNat ≤ bound ∧
    Runs false env m idx s (ps ++ tail).reverse fun final values =>
      ∃ last : Heap, Represent.owned last final values.reverse y ∧
        Calls env m idx xs ps tail y bound n last final

variable {α β : Type} [Represent α] [Represent β] {src m : Module} {idx : Nat}
  {f : α → β} {cost : α → Nat} {x : α} {xs : Arrays} {tail : List Value}

theorem calls (entry : Performance.Entry m idx f cost) (args : Args x xs tail)
    (env : HostEnv Unit) (ps : List Value) (n bound : Nat) {h : Heap} {s : Store Unit}
    (ready : h.At s) (data : placed h s xs ps) (cap : s.memoryCap m 0 ≤ 65535)
    (room : bound ≤ 65536 * s.memoryCap m 0)
    (size : h.top.toNat + n * cost x ≤ bound) :
    Calls env m idx xs ps tail (f x) bound n h s := by
  induction n generalizing h s with
  | zero => exact ⟨ready, data, by simpa using size⟩
  | succ n ih =>
    rw [Nat.succ_mul] at size
    rw [Calls]
    obtain ⟨rep, moves⟩ := args h s ps data
    refine ⟨ready, data, by omega, (entry.trapFree env s h _ x ready (by unfold Heap.Within; omega)
      rep (by rw [moves]; exact Separate.nil) cap).mono ?_⟩
    rintro final values ⟨last, done, value, caps, frame, growth⟩
    rw [moves] at frame
    have keeps := (Heap.Keeps.implements (moved := []) (y := f x) (values := values.reverse)).mpr frame
    exact ⟨last, value, ih done (keep keeps done data) (memoryCap_le_of_caps caps cap)
      (by rw [memoryCap_congr caps]; exact room) (by omega)⟩

def Result {β : Type} [Represent β] (bytes : ByteArray) (name : String)
    (xs : Arrays) (tail : List Value) (y : β) (count bound : Nat) : Prop :=
  ∃ m idx, Wasm.Encoding.decode bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    m.exports.find? (·.name == name) = some {name, funcIdx := idx} ∧
    ∀ env : HostEnv Unit, Load m env xs (initialHeap []) m.initialStore fun before input ps =>
      Calls env m idx xs ps tail y bound count before input

open Performance.Numerical in
theorem result {bytes : ByteArray} (file : Artifact src m bytes) (start : Start src)
    {name : String} (index : src.exports.find? (·.name == name) = some {name, funcIdx := idx})
    (entry : Performance.Entry m idx f cost) (args : Args x xs tail) {n bound : Nat}
    (size : 4096 + charge xs + n * cost x ≤ bound) (fits : bound ≤ 65536 * 65535) :
    Result bytes name xs tail (f x) n bound := by
  have eq := file.equivalent
  have alloc := start.alloc
  rw [← eq.metadata] at alloc index
  refine ⟨m, idx, file.decoded, alloc, index, fun env => ?_⟩
  rw [← eq.initialStore]
  have cap : (src.initialStore : Store Unit).memoryCap m 0 = 65535 := by
    have transfer (s : Store Unit) : s.memoryCap src 0 = s.memoryCap m 0 := by
      rw [← eq.metadata]; rfl
    rw [← transfer]; exact start.cap
  have base : (initialHeap []).top.toNat = 4096 := rfl
  apply load eq start.runtime env xs _ _ start.ready.1 cap.le
    (by unfold Heap.Within; rw [cap]; omega)
  intro before input ps at' caps top _ data
  exact calls entry args env ps n bound at' data (memoryCap_le_of_caps caps cap.le)
    (by rw [memoryCap_congr caps, cap]; exact fits) (by omega)

#print axioms result

end Batch.Resident

namespace Performance.Numerical

def highWater (x y b : Array Float32) (width count : Nat) :=
  4096 + Batch.charge (inputs x y b) + count * (8 * width + 56)

def Retained (file : ByteArray) : Prop :=
  (∀ (x g b : Array Float32) (d : UInt64) (nf : Float32) (count : Nat),
    highWater x g b d.toNat count ≤ 65536 * 65535 →
    Batch.Resident.Result file "layerNorm32" (inputs x g b) [.i64 d, .f32 nf.toBits]
      (Demos.Gpt32.layerNorm32 x g b d nf) count (highWater x g b d.toNat count)) ∧
  (∀ (x w b : Array Float32) (k m : UInt64) (count : Nat),
    highWater x w b m.toNat count ≤ 65536 * 65535 →
    Batch.Resident.Result file "linear32" (inputs x w b) [.i64 k, .i64 m]
      (Demos.Gpt32.linear32 x w b k m) count (highWater x w b m.toNat count))

theorem retained {src m : Module} {bytes : ByteArray} (file : Artifact src m bytes)
    (start : Start src) (entries : Entries m) : Retained bytes := by
  constructor
  · intro x g b d nf count fits
    exact Batch.Resident.result file start start.norm entries.norm (args x g b (d, nf))
      (Nat.le_refl _) fits
  · intro x w b k m count fits
    exact Batch.Resident.result file start start.linear entries.linear (args x w b (k, m))
      (Nat.le_refl _) fits

theorem originalRetained {m : Module} {bytes : ByteArray} (file : Artifact source m bytes) :
    Retained bytes :=
  retained file originalStart (baseline file)

theorem sharedRetained {m : Module} {bytes : ByteArray} (file : Artifact compiled.module m bytes) :
    Retained bytes :=
  retained file sharedStart (candidate file)

#print axioms originalRetained
#print axioms sharedRetained

end Performance.Numerical
