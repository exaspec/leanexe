module

public import TestSupport.FftExtended.Hold

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Library.Numerics.Fourier.Fft.Held

open Extended (prepare planned unPlanned)

def limit (n count : ℕ) : ℕ := 4288 + (16 * n + 56) + count * (64 * n + 224)

def Uses (m : Module) (env : HostEnv Unit) (init idx : Nat) (n : UInt64)
    (f : Array Float → Array Float) (signals : List (Array Float)) (maximum : Nat) : Prop :=
  Runs false env m init m.initialStore [.i64 n] fun store values =>
    ∃ h : Heap, ∃ p : UInt64, values.reverse = [.i64 p] ∧ h.At store ∧
      h.Owned store p (prepare n) ∧ h.top.toNat ≤ maximum ∧
      Calls m env idx p (prepare n) f maximum signals h store

def Session (bytes : ByteArray) : Prop :=
  ∃ m : Module, ∃ init fw inv : ℕ,
    Wasm.Encoding.decode bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    m.exports.find? (·.name == "prepare") = some {name := "prepare", funcIdx := init} ∧
    m.exports.find? (·.name == "planned") = some {name := "planned", funcIdx := fw} ∧
    m.exports.find? (·.name == "unPlanned") = some {name := "unPlanned", funcIdx := inv} ∧
    ∀ (env : HostEnv Unit) (e : ℕ) (signals : List (Array Float)),
      e < 28 → (∀ x ∈ signals, x.size = 2 * 2 ^ e) →
      limit (2 ^ e) signals.length ≤ 65536 * 65535 →
      Uses m env init fw (UInt64.ofNat (2 ^ e)) fft signals (limit (2 ^ e) signals.length) ∧
      Uses m env init inv (UInt64.ofNat (2 ^ e)) ifft signals (limit (2 ^ e) signals.length)

theorem construct {m : Module} (eq : Equivalent Extended.compiled.module m)
    (env : HostEnv Unit) {e : ℕ} (he : e < 28)
    (space : 4288 + (16 * 2^e + 56) ≤ 65536 * 65535) :
    let n := UInt64.ofNat (2^e)
    Runs false env m 30 m.initialStore [.i64 n] fun store values =>
      ∃ (h : Heap) (p : UInt64), values.reverse = [.i64 p] ∧ h.At store ∧
        h.Owned store p (prepare n) ∧ store.memoryCap m 0 = 65535 ∧
        h.top.toNat ≤ 4288 + (16 * 2^e + 56) := by
  have start : Ready Extended.compiled.module Extended.compiled.tables (initialHeap Extended.compiled.tables)
      Extended.compiled.module.initialStore := Ready.initial rfl Extended.compiled.initial
  have base : (initialHeap Extended.compiled.tables).top.toNat = 4288 := by decide +kernel
  have cap : (Extended.compiled.module.initialStore : Store Unit).memoryCap Extended.compiled.module 0 =
      65535 := by decide +kernel
  have cap' : (Extended.compiled.module.initialStore : Store Unit).memoryCap m 0 = 65535 := by
    have same (s : Store Unit) : s.memoryCap m 0 = s.memoryCap Extended.compiled.module 0 := by
      rw [← eq.metadata]; rfl
    rw [same]; exact cap
  let n := UInt64.ofNat (2 ^ e)
  have cost : Extended.compiled.prepare.bound n = 16 * 2 ^ e + 56 := Extended.prepare_bound he
  have fits : (initialHeap Extended.compiled.tables).Within Extended.compiled.module.initialStore
      Extended.compiled.module (Extended.compiled.prepare.bound n) := by
    unfold Heap.Within
    rw [cap, base, cost]
    exact space
  have run := eq.tableEntry Extended.compiled.prepare.trapFree env _ _ [.i64 n] n start.1 fits
    (fun t ht => by
      obtain ⟨i, hi, rfl⟩ := tables_at (tables := Extended.compiled.tables) [0, 1] (by decide) rfl t ht
      exact ⟨start.2.2 i hi, Apart.nil⟩) rfl Separate.nil cap'.le
  rw [← eq.initialStore]
  apply run.mono
  rintro store vals ⟨last, at', ⟨p, value, owned⟩, caps, _, growth⟩
  rw [cost, base] at growth
  exact ⟨last, p, value, at', owned, (memoryCap_congr caps _ _).trans cap', growth⟩

#print axioms construct

theorem session {m : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact Extended.compiled.module m bytes fmt) : Session bytes := by
  have eq := file.equivalent
  have exports : m.exports = Extended.compiled.module.exports := by
    have h := congrArg Module.exports eq.metadata
    exact h
  refine ⟨m, 30, 26, 27, file.decoded, by rw [exports]; rfl,
    by rw [exports]; rfl, by rw [exports]; rfl, by rw [exports]; rfl, ?_⟩
  intro env e signals he shape space
  let n := UInt64.ofNat (2 ^ e)
  have rt : Verified.Runtime Extended.compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  have run := construct eq env he (by unfold limit at space; omega)
  have next {idx : ℕ} {g : Array UInt64 × Array Float → Array Float}
      {B : Array UInt64 × Array Float → Nat} {f : Array Float → Array Float}
      (call : ImplementsA false Extended.compiled.module idx g
        (fun x h s => h.Within s Extended.compiled.module (B x))
        (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
      (spec : ∀ x ∈ signals, g (prepare n, x) = f x ∧
        8 * x.size + 56 + B (prepare n,x) ≤ 64 * 2 ^ e + 224) :
      Uses m env 30 idx n f signals (limit (2 ^ e) signals.length) := by
    apply run.mono
    rintro store vals ⟨last, p, value, at', owned, pages, growth⟩
    have endSize : last.top.toNat + signals.length * (64 * 2 ^ e + 224) ≤
        limit (2 ^ e) signals.length := by
      unfold limit
      omega
    exact ⟨last, p, value, at', owned, by omega, calls eq rt call env p (prepare n) f _
      (64 * 2 ^ e + 224) signals at' owned pages.le
      (by rw [pages]; exact space) endSize spec⟩
  constructor
  · refine next Extended.compiled.planned.trapFree ?_
    intro x hx
    have b := (Extended.groupBounds x he (shape x hx)).2.2.1
    exact ⟨(Extended.plans x he (shape x hx)).1, by unfold n; rw [shape x hx]; omega⟩
  · refine next Extended.compiled.unPlanned.trapFree ?_
    intro x hx
    have b := (Extended.groupBounds x he (shape x hx)).2.2.2
    exact ⟨(Extended.plans x he (shape x hx)).2, by unfold n; rw [shape x hx]; omega⟩

#print axioms session

end Library.Numerics.Fourier.Fft.Held
