module

public import TestSupport.FftPrecision
public import TestSupport.Batch

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Fourier.Fft
open CodeLib.IEEE64 (Finite)
open Finset

namespace FftBench.Roundtrip

private theorem preserve {src dst : Module} (eq : Equivalent src dst) {idx : ℕ}
    {α : Type} [Represent α] {f : α → Array Float} {ts : List (UInt64 × Array UInt64)}
    {B : α → ℕ} (entry : ImplementsTables false src idx f ts (fun x h s => h.Within s src (B x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (tables : List (Array UInt64))
    (lookup : ∀ t ∈ ts, ∃ i, ∃ hi : i < tables.length, t = (tableAddr tables i, tables[i])) :
    Verified.Call dst tables idx f (fun x h s => h.Within s dst (B x))
      (fun x h s h' s' => s'.memoryCaps = s.memoryCaps ∧ h'.top.toNat ≤ h.top.toNat + B x) := by
  apply Verified.ImplementsTables.call _ tables lookup
  intro env s h ps x ready space tabs args separate cap
  have room : h.Within s src (B x) := by
    rw [← eq.metadata]
    exact space
  exact (eq.tableEntry entry env s h ps x ready room tabs args separate cap).mono
    fun _ _ ⟨last, done, own, caps, keep, rise⟩ => ⟨last, done, own, caps, keep, caps, rise⟩

/-- The caller passes the first result pointer to the inverse in the same instance. -/
def PairWith (dst : Module) (tables : List (Array UInt64)) (fw inv : ℕ)
    (args : UInt64 → List Value) (limit : ℕ) (post : Array Float → Array Float → Prop)
    (env : HostEnv Unit) (h : Heap) (s : Store Unit) (p : UInt64) : Prop :=
  Runs false env dst fw s (args p).reverse fun mid values =>
    ∃ (g : Heap) (q : UInt64) (ys : Array Float), values.reverse = [Value.i64 q] ∧
      g.Owned mid q (ys.map Float.toBits) ∧ Ready dst tables g mid ∧
      g.top.toNat ≤ h.top.toNat + limit ∧
      Runs false env dst inv mid (args q).reverse fun last output =>
        ∃ (l : Heap) (z : Array Float), Represent.owned l last output.reverse z ∧
          Ready dst tables l last ∧ l.top.toNat ≤ h.top.toNat + limit ∧ post ys z

def CallsWith (dst : Module) (tables : List (Array UInt64)) (fw inv : ℕ)
    (xs : Array Float) (args : UInt64 → List Value) (limit : ℕ)
    (post : Array Float → Array Float → Prop) : Prop :=
  ∀ (env : HostEnv Unit) (h : Heap) (s : Store Unit) (p : UInt64), Ready dst tables h s →
    h.Borrowed s p (xs.map Float.toBits) → h.Within s dst limit →
    PairWith dst tables fw inv args limit post env h s p

theorem chain {src dst : Module} (eq : Equivalent src dst) {tables : List (Array UInt64)}
    {α : Type} [Represent α] {fw inv : ℕ} {f g : α → Array Float} {ts : List (UInt64 × Array UInt64)}
    {F G : α → ℕ}
    (forward : ImplementsTables false src fw f ts (fun x h s => h.Within s src (F x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + F x))
    (inverse : ImplementsTables false src inv g ts (fun x h s => h.Within s src (G x))
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + G x))
    (lookup : ∀ t ∈ ts, ∃ i, ∃ hi : i < tables.length, t = (tableAddr tables i, tables[i]))
    (arg : Array Float → α) (params : UInt64 → List Value)
    (borrow : ∀ (h : Heap) (s : Store Unit) p (xs : Array Float),
      h.Borrowed s p (xs.map Float.toBits) →
        Represent.borrowed h s (params p) (arg xs) ∧
          Represent.moves s (params p) (arg xs) = [])
    (xs : Array Float) {limit : ℕ} {post : Array Float → Array Float → Prop}
    (fit : F (arg xs) + G (arg (f (arg xs))) ≤ limit)
    (correct : post (f (arg xs)) (g (arg (f (arg xs))))) :
    CallsWith dst tables fw inv xs params limit post := by
  intro env h s p ready input space
  have room : h.Within s dst (F (arg xs)) := by unfold Heap.Within at space ⊢; omega
  obtain ⟨args, moves⟩ := borrow _ _ _ _ input
  refine (preserve eq forward tables lookup env h s _ _ ready args moves room).mono ?_
  rintro mid values ⟨u, first, next, _, _, _, caps, rise⟩
  obtain ⟨q, value, own⟩ : ∃ q, values.reverse = [Value.i64 q] ∧
      u.Owned mid q ((f (arg xs)).map Float.toBits) := first
  refine ⟨u, q, f (arg xs), value, own, next, by omega, ?_⟩
  obtain ⟨args', moves'⟩ := borrow _ _ _ (f (arg xs)) own.borrowed
  have free : u.Within mid dst (G (arg (f (arg xs)))) := by
    unfold Heap.Within at space ⊢
    rw [memoryCap_congr caps]
    omega
  refine (preserve eq inverse tables lookup env u mid _ _ next args' moves' free).mono ?_
  rintro last output ⟨l, result, done, _, _, _, _, used⟩
  exact ⟨l, _, result, done, by omega, correct⟩

def CheckedWith (dst : Module) (tables : List (Array UInt64)) (base : ℕ)
    (fw inv : ℕ) (xs : Array Float) (args : UInt64 → List Value)
    (limit : ℕ) (post : Array Float → Array Float → Prop) : Prop :=
  CallsWith dst tables fw inv xs args limit post ∧
  (base + (8 * xs.size + 56) + limit ≤ 65536 * 65535 →
    ∀ env : HostEnv Unit, Batch.Load dst env [xs.map Float.toBits] (initialHeap tables)
      dst.initialStore fun h s vs =>
        ∃ p : UInt64, vs = [.i64 p] ∧ h.top.toNat ≤ base + (8 * xs.size + 56) ∧
          PairWith dst tables fw inv args limit post env h s p)

theorem fromInitialWith {src dst : Module} (eq : Equivalent src dst)
    (rt : Verified.Runtime src) {tables : List (Array UInt64)}
    (ready : Ready src tables (initialHeap tables) src.initialStore)
    {start : ℕ} (base : (initialHeap tables).top.toNat = start)
    (pages : (src.initialStore : Store Unit).memoryCap src 0 = 65535)
    {fw inv : ℕ} {xs : Array Float} {args : UInt64 → List Value}
    {limit : ℕ} {post : Array Float → Array Float → Prop}
    (run : CallsWith dst tables fw inv xs args limit post) :
    CheckedWith dst tables start fw inv xs args limit post := by
  refine ⟨run, fun space env => ?_⟩
  have cap : (src.initialStore : Store Unit).memoryCap dst 0 = 65535 := by
    have same : (src.initialStore : Store Unit).memoryCap src 0 =
        (src.initialStore : Store Unit).memoryCap dst 0 := by rw [← eq.metadata]; rfl
    exact same.symm.trans pages
  rw [← eq.initialStore]
  apply Batch.load eq rt env _ _ _ ready.1 cap.le
  · unfold Heap.Within
    simp only [cap, Batch.charge, Array.size_map, base, Nat.add_zero]
    omega
  · intro h s vs done caps top keep placed
    rw [Batch.placed] at placed
    obtain ⟨p, rest, rfl, input, last⟩ := placed
    rw [Batch.placed] at last
    subst rest
    simp only [Batch.charge, Array.size_map, base, Nat.add_zero] at top
    have pages := (memoryCap_congr caps dst 0).trans cap
    refine ⟨p, rfl, top, run env h s p ⟨done, pages.le, fun i hi => keep _ _ (ready.2.2 i hi)⟩
      input ?_⟩
    unfold Heap.Within
    rw [pages]
    omega

def Pair (dst : Module) (tables : List (Array UInt64)) (fw inv : ℕ)
    (front : List Value) (limit : ℕ) (post : Array Float → Prop) :=
  PairWith dst tables fw inv (fun p => front ++ [Value.i64 p]) limit (fun _ => post)

def Calls (dst : Module) (tables : List (Array UInt64)) (fw inv : ℕ)
    (xs : Array Float) (front : List Value) (limit : ℕ) (post : Array Float → Prop) : Prop :=
  CallsWith dst tables fw inv xs (fun p => front ++ [Value.i64 p]) limit (fun _ => post)

def Checked (dst : Module) (fw inv : ℕ) (xs : Array Float) (front : List Value)
    (limit : ℕ) (post : Array Float → Prop) : Prop :=
  CheckedWith dst compiled.tables 4288 fw inv xs (fun p => front ++ [Value.i64 p]) limit
    (fun _ => post)

private theorem fromInitial {dst : Module} (eq : Equivalent compiled.module dst)
    {fw inv : ℕ} {xs : Array Float} {front : List Value} {limit : ℕ} {post : Array Float → Prop}
    (run : Calls dst compiled.tables fw inv xs front limit post) :
    Checked dst fw inv xs front limit post := by
  exact fromInitialWith eq ⟨rfl, rfl, rfl, rfl⟩ (Ready.initial rfl compiled.initial)
    (by decide +kernel) (by decide +kernel) run

set_option exponentiation.threshold 4096

def Close (m : ℕ) (xs out : Array Float) : Prop :=
  ∀ k < 2 ^ m, ApproxAt out k (sig xs k) ((72 * m + 4) / 2 ^ 53 *
    (∑ j ∈ range (2 ^ m), ‖sig xs j‖) + 2 ^ m / 2 ^ 1070)

def Signal (dst : Module) (m : ℕ) (xs : Array Float) : Prop :=
  xs.size = 2 * 2 ^ m → (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 970 →
    Checked dst 25 26 xs [] (96 * 2 ^ m + 392)
      fun out => out.size = xs.size ∧ Close m xs out

def Rows (dst : Module) (m : ℕ) (xs : Array Float) : Prop :=
  ∀ b : ℕ, 0 < b → xs.size = 2 * 2 ^ m * b → xs.size < 2 ^ 62 →
    (∀ i < b, (∑ j ∈ range (2 ^ m), ‖sig (blockOf xs (2 ^ m) i) j‖) ≤ 2 ^ 970) →
    Checked dst 27 28 xs [.i64 (UInt64.ofNat (2 ^ m))]
      (16 * xs.size + 80 * 2 ^ m + 448)
      fun out => out.size = xs.size ∧ ∀ i < b, Close m (blockOf xs (2 ^ m) i) (blockOf out (2 ^ m) i)

private theorem signal {dst : Module} (eq : Equivalent compiled.module dst) {m : ℕ}
    (hm : m ≤ 28) {xs : Array Float} (fin : ∀ v ∈ xs, Finite v.toBits) : Signal dst m xs := by
  intro sz small
  obtain ⟨ok, back⟩ := roundtrip_ready _ _ sz hm fin small
  have sy : (fft xs).size = 2 * 2 ^ m := fftWith_size _ _ _ _ sz (by omega) ok
  apply fromInitial eq
  refine chain (F := compiled.fft.bound) (G := compiled.ifft.bound) eq
    compiled.fft.trapFree compiled.ifft.trapFree (tables_at [0, 1] (by decide) rfl)
    id (fun p => [.i64 p]) (fun _ _ p _ hp => ⟨⟨p, rfl, hp⟩, rfl⟩) xs ?_ (roundtrip_complete _ _ sz hm fin small)
  change compiled.fft.bound xs + compiled.ifft.bound (fft xs) ≤ _
  rw [fft_bound xs m sz (by omega) ok, ifft_bound (fft xs) m sy (by omega) back]
  omega

private theorem rows {dst : Module} (eq : Equivalent compiled.module dst) {m : ℕ}
    (hm : m ≤ 28) {xs : Array Float} (fin : ∀ v ∈ xs, Finite v.toBits) : Rows dst m xs := by
  intro b hb sz hs small
  let n := UInt64.ofNat (2 ^ m)
  let y := fftBatch n xs
  obtain ⟨ok, sy, back⟩ := Rectangle.batch_ready hm hb sz hs fin small
  have sy' : y.size = 2 * 2 ^ m * b := sy.trans sz
  have hy : y.size < 2 ^ 62 := lt_of_eq_of_lt sy hs
  apply fromInitial eq
  refine chain (F := compiled.fftBatch.bound) (G := compiled.ifftBatch.bound) eq
    compiled.fftBatch.trapFree compiled.ifftBatch.trapFree (tables_at [0, 1] (by decide) rfl)
    (fun x => (n, x)) (fun p => [.i64 n, .i64 p]) ?_ xs ?_ (Rectangle.batch_roundtrip hm hb sz hs fin small)
  · intro h s p x hp
    exact ⟨⟨[.i64 n], [.i64 p], rfl, rfl, p, rfl, hp⟩, rfl⟩
  · change compiled.fftBatch.bound (n, xs) + compiled.ifftBatch.bound (n, y) ≤ _
    rw [fftBatch_bound xs m b (by omega) sz hs hb ok, ifftBatch_bound y m b (by omega) sy' hy hb back]
    omega

def Holds (bytes : ByteArray) : Prop :=
  ∃ dst, Encoding.decode bytes = .ok dst ∧
    dst.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    dst.exports.find? (·.name == "fft") = some {name := "fft", funcIdx := 25} ∧
    dst.exports.find? (·.name == "ifft") = some {name := "ifft", funcIdx := 26} ∧
    dst.exports.find? (·.name == "fftBatch") = some {name := "fftBatch", funcIdx := 27} ∧
    dst.exports.find? (·.name == "ifftBatch") = some {name := "ifftBatch", funcIdx := 28} ∧
    ∀ (m : ℕ) (xs : Array Float), m ≤ 28 → (∀ v ∈ xs, Finite v.toBits) →
      Signal dst m xs ∧ Rows dst m xs

theorem holds {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : Holds bytes := by
  have eq := file.equivalent
  have exports : dst.exports = compiled.module.exports := by rw [← eq.metadata]
  refine ⟨dst, file.decoded, ?_, ?_, ?_, ?_, ?_, fun _ _ hm fin => ⟨signal eq hm fin, rows eq hm fin⟩⟩
  all_goals rw [exports]; rfl

#print axioms holds

end FftBench.Roundtrip
