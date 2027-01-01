module

public import TestSupport.Batch
public import Library.Numerics.Fourier.Fft.InverseMaster

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Batch

/-- Replacing the arguments between calls preserves each table the entry borrows. -/
theorem tableCalls {α β : Type} [Represent α] [Represent β]
    {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    {idx : Nat} {f : α → β} {B : α → Nat} {ts : List (UInt64 × Array UInt64)}
    (call : ImplementsTables false src idx f ts (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (env : HostEnv Unit) (x : α) (xs : Arrays) (tail : List Value)
    (args : Args x xs tail) (n limit : Nat) {h : Heap} {s : Store Unit}
    (atHeap : h.At s) (tables : ∀ t ∈ ts, h.Borrowed s t.1 t.2)
    (cap : s.memoryCap m 0 ≤ 65535) (room : limit ≤ 65536 * s.memoryCap m 0)
    (size : h.top.toNat + n * (charge xs + B x) ≤ limit) :
    Calls env m idx xs tail (f x) limit n h s := by
  induction n generalizing h s with
  | zero => exact ⟨atHeap, by simpa using size⟩
  | succ n ih =>
    rw [Nat.succ_mul] at size
    rw [Calls]
    apply load eq rt env xs h s atHeap cap (by unfold Heap.Within; omega)
    intro before input ps at' caps top keep placed'
    obtain ⟨borrow, moves⟩ := args before input ps placed'
    have fits : before.Within input src (B x) := by
      rw [eq.within]
      unfold Heap.Within
      rw [memoryCap_congr caps]
      omega
    have cap' := memoryCap_le_of_caps caps cap
    refine ⟨by omega, (eq.tableEntry call env input before _ x at' fits
      (fun t ht => ⟨keep _ _ (tables t ht), by rw [moves]; exact Apart.nil⟩) borrow
      (by rw [moves]; exact Separate.nil) cap').mono ?_⟩
    rintro final values ⟨last, done, value, caps', frame, growth⟩
    refine ⟨last, done, by omega, value, ih done ?_ (memoryCap_le_of_caps caps' cap')
      (by rw [memoryCap_congr (caps'.trans caps)]; exact room) (by omega)⟩
    intro t ht
    refine LeanExe.ProofKit.BorrowedKept.borrowed_kept (keep _ _ (tables t ht)) done ?_
    intro r hr pos
    have h := frame r hr pos (by rw [moves]; exact Apart.nil)
    exact ⟨h.1, h.2.1⟩

theorem tableResult {α β : Type} [Represent α] [Represent β]
    {src m : Module} {bytes : ByteArray} {fmt : OutputFormat} (file : Artifact src m bytes fmt)
    (rt : Verified.Runtime src)
    (entry : src.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0})
    {name : String} {idx : Nat} {f : α → β} {B : α → Nat}
    {ts : List (UInt64 × Array UInt64)}
    (call : ImplementsTables false src idx f ts (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (index : src.exports.find? (·.name == name) = some {name, funcIdx := idx})
    {tables : List (Array UInt64)} (ready : Ready src tables (initialHeap tables) src.initialStore)
    (lookup : ∀ t ∈ ts, ∃ i, ∃ hi : i < tables.length, t = (tableAddr tables i, tables[i]))
    {x : α} {xs : Arrays} {tail : List Value} (args : Args x xs tail)
    {n limit : Nat}
    (size : (initialHeap tables).top.toNat + n * (charge xs + B x) ≤ limit)
    (room : limit ≤ 65536 * (src.initialStore : Store Unit).memoryCap src 0) :
    Result bytes name xs tail (f x) n limit := by
  have eq := file.equivalent
  rw [← eq.metadata] at entry index
  refine ⟨m, idx, initialHeap tables, file.decoded, entry, index, ?_, ?_⟩
  · rw [← eq.initialStore]
    exact ready.1
  · intro env
    rw [← eq.initialStore]
    have hm : (src.initialStore : Store Unit).memoryCap src 0 =
        (src.initialStore : Store Unit).memoryCap m 0 := by rw [← eq.metadata]; rfl
    refine tableCalls eq rt call env x xs tail args n limit ready.1 ?_
      (hm ▸ ready.2.1) (by rw [← hm]; exact room) size
    intro t ht
    obtain ⟨i, hi, rfl⟩ := lookup t ht
    exact ready.2.2 i hi

theorem doubles (x : Array Float) : Args x [x.map Float.toBits] [] := by
  intro h s vs ps
  exact words (x.map Float.toBits) h s vs ps

#print axioms tableCalls
#print axioms tableResult
#print axioms doubles

end Batch

namespace FftBench

open Library.Numerics.Fourier.Fft

/-- The tables end at 4288.  A call places one input and allocates at most the inverse's bound. -/
def budget (n count : Nat) : Nat := 4288 + count * (72 * n + 280)

def Runs (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) (m timed : Nat), m ≤ 28 → xs.size = 2 * 2 ^ m →
    budget (2 ^ m) (timed + 1) ≤ 65536 * 65535 →
    Batch.Result bytes "fft" [xs.map Float.toBits] [] (fft xs) (timed + 1)
        (budget (2 ^ m) (timed + 1)) ∧
      Batch.Result bytes "ifft" [xs.map Float.toBits] [] (ifft xs) (timed + 1)
        (budget (2 ^ m) (timed + 1))

theorem runs {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : Runs bytes := by
  intro xs m timed hm size room
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have initial : Ready compiled.module compiled.tables (initialHeap compiled.tables)
      compiled.module.initialStore := Ready.initial rfl compiled.initial
  have rt : Verified.Runtime compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap compiled.tables).top.toNat = 4288 := by decide +kernel
  have cap : (compiled.module.initialStore : Store Unit).memoryCap compiled.module 0 = 65535 :=
    by decide +kernel
  constructor
  · refine Batch.tableResult (B := compiled.fft.bound) file rt rfl compiled.fft.trapFree rfl
      initial (tables_at [0, 1] (by decide) rfl) (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, budget, Batch.charge, Array.size_map, size]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases ok : massOk xs 0 xs.size.toUInt64 with
    | false => rw [fft_bound_reject xs hs (.inr ok)]; omega
    | true => rw [fft_bound xs m size (by omega) ok]; omega
  · refine Batch.tableResult (B := compiled.ifft.bound) file rt rfl compiled.ifft.trapFree rfl
      initial (tables_at [0, 1] (by decide) rfl) (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, budget, Batch.charge, Array.size_map, size]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases ok : massOk xs 0 xs.size.toUInt64 with
    | false => rw [ifft_bound_reject xs hs (.inr ok)]; omega
    | true => rw [ifft_bound xs m size (by omega) ok]; omega

#print axioms runs

end FftBench
