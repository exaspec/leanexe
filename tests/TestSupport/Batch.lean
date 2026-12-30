module

public import Verified.Memory.Master
public import Verified.Examples.HostArrays

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Batch

abbrev Arrays := List (Array UInt64)

def charge : Arrays → Nat
  | [] => 0
  | a :: tail => 8 * a.size + 56 + charge tail

def placed (h : Heap) (s : Store Unit) : Arrays → List Value → Prop
  | [], vs => vs = []
  | a :: tail, vs => ∃ p more, vs = .i64 p :: more ∧ h.Borrowed s p a ∧ placed h s tail more

def Load (m : Module) (env : HostEnv Unit) :
    Arrays → Heap → Store Unit → (Heap → Store Unit → List Value → Prop) → Prop
  | [], h, s, next => next h s []
  | a :: tail, h, s, next =>
    Runs false env m 0 s [.i64 (arrayBytes a.size)] fun final out =>
      ∃ p : UInt64, out = [.i64 p] ∧
        Load m env tail (place h s a).heap (writeArray final p a)
          (fun h' s' vs => next h' s' (.i64 p :: vs))

theorem load {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    (env : HostEnv Unit) (args : Arrays) (h : Heap) (s : Store Unit)
    (ready : h.At s) (cap : s.memoryCap m 0 ≤ 65535) (room : h.Within s m (charge args))
    {next : Heap → Store Unit → List Value → Prop}
    (step : ∀ h' s' vs, Heap.At h' s' → s'.memoryCaps = s.memoryCaps →
      h'.top.toNat ≤ h.top.toNat + charge args →
      (∀ p a, h.Borrowed s p a → h'.Borrowed s' p a) →
      placed h' s' args vs → next h' s' vs) :
    Load m env args h s next := by
  induction args generalizing h s next with
  | nil => exact step h s [] ready rfl (Nat.le_refl _) (fun _ _ hp => hp) rfl
  | cons a tail ih =>
    rw [Load]
    have bound : h.top.toNat + (8 * a.size + 56 + charge tail) ≤ 65536 * s.memoryCap m 0 := room
    have size : a.size < 536870912 := by omega
    have need : (allocSize (arrayBytes a.size)).toNat = 8 * (a.size + 1) := by
      rw [allocSize_arrayBytes size, arrayBytes_toNat size]
    have cap' : s.memoryCap src 0 ≤ 65535 := by rw [← eq.metadata]; exact cap
    have space : h.Within s src (48 + 8 * (a.size + 1)) := by
      rw [eq.within]
      unfold Heap.Within
      omega
    apply eq.transfer
    refine (alloc_spec_runs false rt.memory32 rt.imports rt.alloc env h s (arrayBytes a.size)
      ready (by rw [arrayBytes_toNat size]; omega) cap'
      fun _ => Heap.Within.room (by rw [need]; exact space) cap').mono ?_
    rintro final out ⟨fits, rfl, rfl⟩
    let b := place h s a
    refine ⟨b.ptr, rfl, ?_⟩
    have new : h.NewArray s b.heap b.store b.ptr a := place_newArray ready fits size
    have top : b.heap.top.toNat ≤ h.top.toNat + 8 * a.size + 56 := place_top fits size
    refine ih b.heap b.store new.at_ (memoryCap_le_of_caps new.caps cap) ?_
      (next := fun h' s' vs => next h' s' (.i64 b.ptr :: vs)) ?_
    · unfold Heap.Within
      rw [memoryCap_congr new.caps]
      omega
    · intro h' s' vs at' caps top' keep args'
      exact step h' s' _ at' (caps.trans new.caps) (by rw [charge]; omega)
        (fun p xs hp => keep _ _ (new.borrowed p xs hp))
        ⟨b.ptr, vs, rfl, keep _ _ new.owned.borrowed, args'⟩

#print axioms load

def Args {α : Type} [Represent α] (x : α) (xs : Arrays) (tail : List Value) : Prop :=
  ∀ h s vs, placed h s xs vs →
    Represent.borrowed h s (vs ++ tail) x ∧ Represent.moves s (vs ++ tail) x = []

def Calls {β : Type} [Represent β] (env : HostEnv Unit) (m : Module) (idx : Nat)
    (xs : Arrays) (tail : List Value) (y : β) (limit : Nat) : Nat → Heap → Store Unit → Prop
  | 0, h, s => h.At s ∧ h.top.toNat ≤ limit
  | n + 1, h, s => Load m env xs h s fun before input ps =>
    before.top.toNat ≤ limit ∧
    Runs false env m idx input (ps ++ tail).reverse fun final values =>
      ∃ last : Heap, last.At final ∧ last.top.toNat ≤ limit ∧
        Represent.owned last final values.reverse y ∧
        Calls env m idx xs tail y limit n last final

theorem calls {α β : Type} [Represent α] [Represent β]
    {src m : Module} (eq : Equivalent src m) (rt : Verified.Runtime src)
    {idx : Nat} {f : α → β} {P : α → Heap → Store Unit → Prop} {B : α → Nat}
    (call : ImplementsA false m idx f P (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (env : HostEnv Unit) (x : α) (xs : Arrays) (tail : List Value)
    (args : Args x xs tail) (pre : ∀ h s, h.Within s m (B x) → P x h s)
    (n limit : Nat) {h : Heap} {s : Store Unit} (ready : h.At s)
    (cap : s.memoryCap m 0 ≤ 65535) (room : limit ≤ 65536 * s.memoryCap m 0)
    (size : h.top.toNat + n * (charge xs + B x) ≤ limit) :
    Calls env m idx xs tail (f x) limit n h s := by
  induction n generalizing h s with
  | zero => exact ⟨ready, by simpa using size⟩
  | succ n ih =>
    rw [Nat.succ_mul] at size
    rw [Calls]
    apply load eq rt env xs h s ready cap (by unfold Heap.Within; omega)
    intro before input ps at' caps top _ placed'
    have fits : before.Within input m (B x) := by
      unfold Heap.Within
      rw [memoryCap_congr caps]
      omega
    obtain ⟨borrow, moves⟩ := args before input ps placed'
    have cap' := memoryCap_le_of_caps caps cap
    refine ⟨by omega, (call env input before _ x at' (pre _ _ fits) borrow
      (by rw [moves]; exact Separate.nil) cap').mono ?_⟩
    rintro final values ⟨last, done, value, caps', _, growth⟩
    exact ⟨last, done, by omega, value, ih done (memoryCap_le_of_caps caps' cap')
      (by rw [memoryCap_congr (caps'.trans caps)]; exact room) (by omega)⟩

#print axioms calls

def Result {β : Type} [Represent β] (bytes : ByteArray) (name : String)
    (xs : Arrays) (tail : List Value) (y : β) (count limit : Nat) : Prop :=
  ∃ m idx h, Wasm.Encoding.decode bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    m.exports.find? (·.name == name) = some {name, funcIdx := idx} ∧
    h.At m.initialStore ∧
    ∀ env : HostEnv Unit, Calls env m idx xs tail y limit count h m.initialStore

theorem result {α β : Type} [Represent α] [Represent β]
    {src m : Module} {bytes : ByteArray} {fmt : OutputFormat} (file : Artifact src m bytes fmt)
    (rt : Verified.Runtime src)
    (entry : src.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0})
    {name : String} {idx : Nat} {f : α → β} {P : α → Heap → Store Unit → Prop} {B : α → Nat}
    (call : ImplementsA false m idx f P (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (index : src.exports.find? (·.name == name) = some {name, funcIdx := idx})
    {ts : List (Array UInt64)} (ready : Ready src ts (initialHeap ts) src.initialStore)
    {x : α} {xs : Arrays} {tail : List Value} (args : Args x xs tail)
    (pre : ∀ h s, h.Within s m (B x) → P x h s)
    {n limit : Nat}
    (size : (initialHeap ts).top.toNat + n * (charge xs + B x) ≤ limit)
    (room : limit ≤ 65536 * (src.initialStore : Store Unit).memoryCap src 0) :
    Result bytes name xs tail (f x) n limit := by
  have eq := file.equivalent
  rw [← eq.metadata] at entry index
  refine ⟨m, idx, initialHeap ts, file.decoded, entry, index, ?_, ?_⟩
  · rw [← eq.initialStore]
    exact ready.1
  · intro env
    rw [← eq.initialStore]
    have capTransfer (s : Store Unit) : s.memoryCap src 0 = s.memoryCap m 0 := by
      rw [← eq.metadata]
      rfl
    apply calls eq rt call env x xs tail args pre n limit ready.1 _ _ size
    · rw [← capTransfer]; exact ready.2.1
    · rw [← capTransfer]; exact room

#print axioms result

theorem words (x : Array UInt64) : Args x [x] [] := by
  intro h s vs ps
  rw [placed] at ps
  obtain ⟨p, rest, rfl, hp, he⟩ := ps
  rw [placed] at he
  subst rest
  exact ⟨⟨p, rfl, hp⟩, rfl⟩

theorem scalar {α : Type} [Scalar α] (x : α) : Args x [] (Scalar.values x) := by
  intro h s vs ps
  rw [placed] at ps
  subst vs
  exact ⟨rfl, rfl⟩

theorem cons {α β : Type} [Represent α] [Represent β] {x : α} {y : β}
    {a : Array UInt64} {xs : Arrays} {tail : List Value} (ha : Args x [a] [])
    (width : Represent.width x = 1) (hb : Args y xs tail) :
    Args (x, y) (a :: xs) tail := by
  intro h s vs ps
  rw [placed] at ps
  obtain ⟨p, rest, rfl, hp, he⟩ := ps
  obtain ⟨a1, a2⟩ := ha h s [.i64 p] ⟨p, [], rfl, hp, rfl⟩
  obtain ⟨b1, b2⟩ := hb h s rest he
  refine ⟨⟨[.i64 p], rest ++ tail, rfl, a1, b1⟩, ?_⟩
  change Represent.moves s ((.i64 p :: (rest ++ tail)).take (Represent.width x)) x ++
    Represent.moves s ((.i64 p :: (rest ++ tail)).drop (Represent.width x)) y = []
  rw [width]
  exact congrArg₂ List.append a2 b2

theorem floats (x : Array Float32) :
    Args x [x.map fun f => f.toBits.toUInt64] [] := by
  intro h s vs ps
  exact words (x.map fun f => f.toBits.toUInt64) h s vs ps

theorem flat {α : Type} [Flat α UInt64] (x : Array α) :
    Args x [x.map Flat.flat] [] := by
  have eq : flatWords x = x.map Flat.flat := by
    cases x with
    | mk l =>
      simp [flatWords, Scalar.values, Value.word]
      induction l <;> simp_all
  intro h s vs ps
  rw [← eq] at ps
  exact words (flatWords x) h s vs ps

#print axioms words
#print axioms scalar
#print axioms cons
#print axioms floats
#print axioms flat

end Batch
