module

public import TestSupport.FftVector.Layout
public import LeanExe.ProofKit.MemoryFrame

@[expose] public section

/-! The in-place array contains the current stage at completed positions and the preceding stage elsewhere. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

def sample (x : Array Float) (i : Nat) : C := (x[2 * i]!, x[2 * i + 1]!)

structure Job (α : Type) where
  layout : Layout
  initial : Store α
  x : Array Float
  y : Array Float
  tw : Array C

variable {α : Type} {J : Job α} {s : Store α} {d j b k e i n : Nat}

def Job.values (J : Job α) (input : Array Float) (j i : Nat) : C :=
  sample (bufs J.tw (UInt64.ofNat (2 ^ J.layout.m)) input j) i

def Job.atPoint (J : Job α) (s : Store α) (j i : Nat) :=
  Holds s (J.layout.data i) (J.values J.x j i) (J.values J.y j i)

abbrev Frame (P : Layout) (s₀ s : Store α) : Prop :=
  LeanExe.ProofKit.Memory.WritesRange s₀ s P.base (P.base + 32 * 2 ^ P.m)

structure Stable (J : Job α) (s : Store α) : Prop where
  toFrame : Frame J.layout J.initial s
  phases : ∀ i < 2 ^ J.layout.m / 2, Factor s (J.layout.coef i) J.tw[i]!

structure AtLevel (J : Job α) (j : Nat) (s : Store α) : Prop extends Stable J s where
  data : ∀ i < 2 ^ J.layout.m, J.atPoint s j i

structure AtWorker (J : Job α) (d j n : Nat) (s : Store α) : Prop extends Stable J s where
  points : ∀ b < 2 ^ d, ∀ k < 2 ^ j, ∀ e < 2,
    J.atPoint s (if worker j b k < n then j + 1 else j) (point j b k e)

theorem AtLevel.start (h : AtLevel J j s) (height : J.layout.m = d + j + 1) :
    AtWorker J d j 0 s := by
  refine ⟨h.toStable, fun b hb k hk e he => ?_⟩
  simp only [Nat.not_lt_zero, ↓reduceIte]
  exact h.data _ (height.symm ▸ point_lt hb hk he)

theorem AtWorker.finish (h : AtWorker J d j (2 ^ (d + j)) s)
    (height : J.layout.m = d + j + 1) : AtLevel J (j + 1) s := by
  refine ⟨h.toStable, fun i hi => ?_⟩
  rw [height] at hi
  obtain ⟨b, hb, k, hk, e, he, rfl⟩ := point_cover hi
  simpa only [ite_eq_left (worker_lt hb hk)] using h.points b hb k hk e he

theorem Stable.put (h : Stable J s) (hi : i < 2 ^ J.layout.m) (a b : C) :
    Stable J (FftVector.put s (J.layout.data i) a b) := by
  refine ⟨h.toFrame.trans ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro z hz
    rw [put_outside _ _ _ (Layout.room hi)]
    rw [Layout.index hi.le]
    omega
  · intro q hq
    exact (h.phases q hq).put_away _ _ (Layout.coefRoom hq) (Layout.room hi)
      (Layout.separate hq hi)

theorem Job.atPoint.away (h : J.atPoint s j i) (hi : i < 2 ^ J.layout.m)
    (hn : n < 2 ^ J.layout.m) (hne : i ≠ n) (a b : C) :
    J.atPoint (put s (J.layout.data n) a b) j i :=
  Holds.put_away h a b (Layout.room hi) (Layout.room hn) (Layout.diff hi hn hne)

theorem sample_copy (xs : Array Float) {m i : Nat} (hm : m < 62) (hi : i < 2 ^ m) :
    sample (copy xs m) i = sample xs (Exact.bitrev m i) := by
  have spec := copy_get xs m i 0 hm hi (by decide)
  simp only [Nat.add_zero] at spec
  rw [sample, copy, spec, copy_get _ _ _ 1 hm hi (by decide)]
  rfl

def stage (tw : Array C) (m : Nat) (input : Array Float) (j i : Nat) : C :=
  sample (bufs tw (UInt64.ofNat (2 ^ m)) input j) i

theorem stage_next (tw : Array C) (m : Nat) (input : Array Float) (hm : m < 62)
    (height : m = d + j + 1) (hb : b < 2 ^ d) (hk : k < 2 ^ j) (he : e < 2) :
    stage tw m input (j + 1) (point j b k e) =
      (if e = 0 then upper else lower)
        (stage tw m input j (point j b k 0)) (stage tw m input j (point j b k 1)) tw[k * 2 ^ d]! := by
  have sz := two_pow_toNat m hm
  have inRange := point_lt hb hk he
  unfold stage
  rw [height] at hm sz ⊢
  let a := bufs tw (UInt64.ofNat (2 ^ (d + j + 1))) input j
  obtain ⟨real, imag⟩ := coordinates tw a hm hb hk he
  rw [sample, bufs, LeanExe.Dialect.build_get (by rw [sz]; omega),
    LeanExe.Dialect.build_get (by rw [sz]; omega)]
  change (entry tw _ _ a (UInt64.ofNat (slot j b k e 0)),
    entry tw _ _ a (UInt64.ofNat (slot j b k e 1))) = _
  rw [real, imag]
  split <;> rfl

theorem Job.values_next (J : Job α) (input : Array Float)
    (height : J.layout.m = d + j + 1) (hb : b < 2 ^ d) (hk : k < 2 ^ j) (he : e < 2) :
    J.values input (j + 1) (point j b k e) =
      (if e = 0 then upper else lower)
        (J.values input j (point j b k 0)) (J.values input j (point j b k 1)) J.tw[k * 2 ^ d]! :=
  stage_next J.tw J.layout.m input (by have := J.layout.small; omega) height hb hk he

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

variable {α : Type} {J : Job α} {s : Store α} {d j b k e : Nat}

def Job.butterfly (J : Job α) (s : Store α) (d j b k : Nat) : Store α :=
  let p := point j b k 0
  let q := point j b k 1
  output s (J.layout.data p) (J.layout.data q)
    (J.values J.x j p) (J.values J.y j p) (J.values J.x j q) (J.values J.y j q)
    J.tw[k * 2 ^ d]!

theorem AtWorker.get (h : AtWorker J d j (worker j b k) s)
    (hb : b < 2 ^ d) (hk : k < 2 ^ j) (he : e < 2) :
    J.atPoint s j (point j b k e) := by
  simpa only [Nat.lt_irrefl, ↓reduceIte] using h.points b hb k hk e he

theorem AtWorker.advance (h : AtWorker J d j (worker j b k) s)
    (height : J.layout.m = d + j + 1) (hb : b < 2 ^ d) (hk : k < 2 ^ j) :
    AtWorker J d j (worker j b k + 1) (J.butterfly s d j b k) := by
  have hp : point j b k 0 < 2 ^ J.layout.m := by rw [height]; exact point_lt hb hk (by decide)
  have hq : point j b k 1 < 2 ^ J.layout.m := by rw [height]; exact point_lt hb hk (by decide)
  have neq : point j b k 0 ≠ point j b k 1 := fun eq =>
    Nat.zero_ne_one (point_eq hk (by decide) hk (by decide) eq).2.2
  have left := h.get hb hk (show 0 < 2 by decide)
  have right := h.get hb hk (show 1 < 2 by decide)
  have rc := Holds.room right
  unfold Job.butterfly output
  dsimp only
  refine ⟨(h.toStable.put hp _ _).put hq _ _, ?_⟩
  intro b' hb' k' hk' e' he'
  by_cases same : worker j b' k' = worker j b k
  · obtain ⟨rfl, rfl⟩ := worker_unique hk hk' same
    rw [ite_eq_left (by omega)]
    unfold Job.atPoint
    rw [Job.values_next J J.x height hb hk he', Job.values_next J J.y height hb hk he']
    interval_cases e'
    · exact (put_here _ _ _ (Layout.room hp) (Holds.room left)).put_away _ _
        (Layout.room hp) (Layout.room hq) (Layout.diff hp hq neq)
    · exact put_here _ _ _ (Layout.room hq) rc
  · have hi : point j b' k' e' < 2 ^ J.layout.m := by rw [height]; exact point_lt hb' hk' he'
    have other : ∀ e < 2, point j b' k' e' ≠ point j b k e := by
      intro e he eq
      obtain ⟨rfl, rfl, _⟩ := point_eq hk' he' hk he eq
      exact same rfl
    have lt : worker j b' k' < worker j b k + 1 ↔ worker j b' k' < worker j b k := by omega
    simp only [lt]
    exact ((h.points b' hb' k' hk' e' he').away hi hp (other 0 (by decide)) _ _).away
      hi hq (other 1 (by decide)) _ _

end FftVector
