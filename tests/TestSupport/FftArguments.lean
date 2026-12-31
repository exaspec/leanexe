module

public import TestSupport.FftTiming
public import Library.Numerics.Fourier.Fft.InverseMaster

@[expose] public section

/-! A repeated call with scalar arguments followed by borrowed arrays and a read-only table. -/

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Batch.Front

def Args {α : Type} [Represent α] (x : α) (xs : Arrays) (front : List Value) : Prop :=
  ∀ h s vs, placed h s xs vs →
    Represent.borrowed h s (front ++ vs) x ∧ Represent.moves s (front ++ vs) x = []

def Calls {β : Type} [Represent β] (env : HostEnv Unit) (m : Module) (idx : Nat)
    (xs : Arrays) (front : List Value) (y : β) (limit : Nat) : Nat → Heap → Store Unit → Prop
  | 0, h, s => h.At s ∧ h.top.toNat ≤ limit
  | n + 1, h, s => Load m env xs h s fun before input ps =>
    before.top.toNat ≤ limit ∧
    Runs false env m idx input (front ++ ps).reverse fun final values =>
      ∃ last : Heap, last.At final ∧ last.top.toNat ≤ limit ∧
        Represent.owned last final values.reverse y ∧
        Calls env m idx xs front y limit n last final

def Result {β : Type} [Represent β] (bytes : ByteArray) (name : String)
    (xs : Arrays) (front : List Value) (y : β) (count limit : Nat) : Prop :=
  ∃ m idx h, Wasm.Encoding.decode bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    m.exports.find? (·.name == name) = some {name, funcIdx := idx} ∧
    h.At m.initialStore ∧
    ∀ env : HostEnv Unit, Calls env m idx xs front y limit count h m.initialStore

theorem tableCalls {α β : Type} [Represent α] [Represent β]
    {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    {idx : Nat} {f : α → β} {B : α → Nat} {ts : List (UInt64 × Array UInt64)}
    (call : ImplementsTables false src idx f ts (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (env : HostEnv Unit) (x : α) (xs : Arrays) (front : List Value)
    (args : Args x xs front) (n limit : Nat) {h : Heap} {s : Store Unit}
    (atHeap : h.At s) (tables : ∀ t ∈ ts, h.Borrowed s t.1 t.2)
    (cap : s.memoryCap m 0 ≤ 65535) (room : limit ≤ 65536 * s.memoryCap m 0)
    (size : h.top.toNat + n * (charge xs + B x) ≤ limit) :
    Calls env m idx xs front (f x) limit n h s := by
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
    {x : α} {xs : Arrays} {front : List Value} (args : Args x xs front)
    {n limit : Nat}
    (size : (initialHeap tables).top.toNat + n * (charge xs + B x) ≤ limit)
    (room : limit ≤ 65536 * (src.initialStore : Store Unit).memoryCap src 0) :
    Result bytes name xs front (f x) n limit := by
  have eq := file.equivalent
  rw [← eq.metadata] at entry index
  refine ⟨m, idx, initialHeap tables, file.decoded, entry, index, ?_, ?_⟩
  · rw [← eq.initialStore]
    exact ready.1
  · intro env
    rw [← eq.initialStore]
    have hm : (src.initialStore : Store Unit).memoryCap src 0 =
        (src.initialStore : Store Unit).memoryCap m 0 := by rw [← eq.metadata]; rfl
    refine tableCalls eq rt call env x xs front args n limit ready.1 ?_
      (hm ▸ ready.2.1) (by rw [← hm]; exact room) size
    intro t ht
    obtain ⟨i, hi, rfl⟩ := lookup t ht
    exact ready.2.2 i hi

theorem sized (n : UInt64) (xs : Array Float) : Args (n, xs) [xs.map Float.toBits] [.i64 n] := by
  intro h s vs ps
  obtain ⟨a, b⟩ := doubles xs h s vs ps
  rw [List.append_nil] at a b
  refine ⟨⟨[.i64 n], vs, rfl, rfl, a⟩, ?_⟩
  change [] ++ Represent.moves s vs xs = []
  rw [b]
  rfl

#print axioms tableResult
#print axioms sized

end Batch.Front
