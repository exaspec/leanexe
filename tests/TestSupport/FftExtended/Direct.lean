module

public import TestSupport.FftRoundtrip
public import TestSupport.FftTiming

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open FftBench.Roundtrip

namespace Library.Numerics.Fourier.Fft.Extended.Direct

/-- Both calls use the same trailing arguments.  Only the first input needs host placement. -/
def Result (bytes : ByteArray) (tables : List (Array UInt64)) (f g : String) (xs : Array Float)
    (tail : List Value) (limit : ℕ) (y z : Array Float) : Prop :=
  ∃ (dst : Module) (fw inv : ℕ), Encoding.decode bytes = .ok dst ∧
    dst.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    dst.exports.find? (·.name == f) = some {name := f, funcIdx := fw} ∧
    dst.exports.find? (·.name == g) = some {name := g, funcIdx := inv} ∧
    CheckedWith dst tables 4288 fw inv xs (fun p => .i64 p :: tail) limit
      (fun first last => first = y ∧ last = z)

theorem result {α : Type} [Represent α] {src dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact src dst bytes fmt) (rt : Verified.Runtime src)
    (alloc : src.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0})
    {fw inv : ℕ} {f g : α → Array Float} {ts : List (UInt64 × Array UInt64)} {F G : α → ℕ}
    (forward : ImplementsTables false src fw f ts (fun x h s => h.Within s src (F x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + F x))
    (inverse : ImplementsTables false src inv g ts (fun x h s => h.Within s src (G x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + G x))
    {first last : String}
    (one : src.exports.find? (·.name == first) = some {name := first, funcIdx := fw})
    (two : src.exports.find? (·.name == last) = some {name := last, funcIdx := inv})
    {tables : List (Array UInt64)} (ready : Ready src tables (initialHeap tables) src.initialStore)
    (base : (initialHeap tables).top.toNat = 4288)
    (pages : (src.initialStore : Store Unit).memoryCap src 0 = 65535)
    (lookup : ∀ t ∈ ts, ∃ i, ∃ hi : i < tables.length, t = (tableAddr tables i, tables[i]))
    (arg : Array Float → α) {tail : List Value}
    (args : ∀ v, Batch.Args (arg v) [v.map Float.toBits] tail)
    {xs y z : Array Float} {limit : ℕ} (first_eq : f (arg xs) = y) (last_eq : g (arg y) = z)
    (fit : F (arg xs) + G (arg y) ≤ limit) :
    Result bytes tables first last xs tail limit y z := by
  have eq := file.equivalent
  rw [← eq.metadata] at alloc one two
  refine ⟨dst, fw, inv, file.decoded, alloc, one, two, fromInitialWith eq rt ready base pages ?_⟩
  refine chain (F := F) (G := G) eq forward inverse lookup arg _ ?_ xs ?_ ?_
  · intro h s p v input
    exact args v h s [.i64 p] ⟨p, [], rfl, input, rfl⟩
  · rw [first_eq]
    exact fit
  · rw [first_eq, last_eq]
    exact ⟨rfl, rfl⟩

#print axioms result

end Library.Numerics.Fourier.Fft.Extended.Direct
