module

public import TestSupport.FftVector.Permutation
public import TestSupport.FftVector.Stages
public import Verified.Wasi.Scratch
public import Library.Numerics.Fourier.Fft.Propagation

@[expose] public section

/-! The permutation, stages, and forward error bound for a pair of rows in the same memory. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Exact

structure Plan extends Layout where
  start : Nat
  limit : start + 8 * (swaps m).length < 2 ^ 32
  apart : base + 32 * 2 ^ m ≤ start ∨ start + 8 * (swaps m).length ≤ base

namespace Plan

def ptr (A : Plan) (k : Nat) := u (A.start + 8 * k)
def count (A : Plan) := (swaps A.m).length
def stop (A : Plan) := A.ptr A.count
def args (A : Plan) := args5 (u A.base) (u A.phase) A.len (u A.start) A.stop

def Schedule (A : Plan) (s : Store α) :=
  ∀ k, ∀ hk : k < A.count,
    let a := (swaps A.m)[k]
    Pointers s (A.ptr k) (A.data a) (A.data (bitrev A.m a))

variable {α : Type} {A : Plan} {s s₀ : Store α} {k : Nat}

theorem ptr_nat (hk : k ≤ A.count) : (A.ptr k).toNat = A.start + 8 * k := by
  have := A.limit
  unfold count at hk
  exact nat_u (by omega)

theorem past (hk : k ≤ A.count) : A.ptr k < A.stop ↔ k < A.count := by
  rw [stop, UInt32.lt_iff_toNat_lt, ptr_nat hk, ptr_nat le_rfl]
  omega

theorem next (A : Plan) (k : Nat) : 8 + A.ptr k = A.ptr (k + 1) := by
  change u 8 + _ = _
  rw [ptr, ptr, u_add]
  congr 1
  omega

theorem first (A : Plan) : A.ptr 0 = u A.start := by simp [ptr]

theorem records (sch : A.Schedule s₀) (frame : Frame A.toLayout s₀ s)
    (hk : k < A.count) :
    let a := (swaps A.m)[k]
    Pointers s (A.ptr k) (A.data a) (A.data (bitrev A.m a)) := by
  have orig := sch k hk
  have start := ptr_nat hk.le
  have end' := A.limit
  have away := A.apart
  unfold count at hk
  have hi : (A.ptr k + 4).toNat = (A.ptr k).toNat + 4 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]
    omega
  refine ⟨frame.2.1.symm ▸ orig.room, ?_, ?_⟩
  · exact (Verified.Wasi.read32_congr _ fun i lt => frame.2.2 _ (by omega)).trans orig.left
  · exact (Verified.Wasi.read32_congr _ fun i lt => frame.2.2 _ (by omega)).trans orig.right

theorem preserved (sch : A.Schedule s₀) (frame : Frame A.toLayout s₀ s) : A.Schedule s :=
  fun _ hk => records sch frame hk

end Plan

structure Permuted (J : Job α) (k : Nat) (s : Store α) : Prop extends Stable J s where
  data : ∀ i < 2 ^ J.layout.m,
    Holds s (J.layout.data i) (sample J.x (fromIndex J.layout.m k i))
      (sample J.y (fromIndex J.layout.m k i))

theorem Permuted.finish {J : Job α} {s : Store α} (h : Permuted J (swaps J.layout.m).length s) :
    Rows J.layout s (copy J.x J.layout.m) (copy J.y J.layout.m) := by
  intro i hi
  have hm := J.layout.small
  have copied : ∀ z, sample (copy z J.layout.m) i = sample z (bitrev J.layout.m i) := by
    intro z
    have spec := copy_get z J.layout.m i 0 (by omega) hi (by decide)
    simp only [Nat.add_zero] at spec
    rw [sample, copy, spec, copy_get _ _ _ 1 (by omega) hi (by decide)]
    rfl
  rw [copied, copied]
  simpa only [from_last hi] using h.data i hi

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open Library.Numerics.Fourier.Fft.Exact

variable {α : Type} {J : Job α} {k : Nat} {s s₀ : Store α} {A : Plan} {x y : Array Float}
  {m : Wasm.Module} {Q : Assertion α} {env : HostEnv α}

def Job.exchanged (J : Job α) (s : Store α) (a b : Nat) :=
  put (put s (J.layout.data a) (sample J.x b) (sample J.y b))
    (J.layout.data b) (sample J.x a) (sample J.y a)

theorem Permuted.before (h : Permuted J k s) (hk : k < (swaps J.layout.m).length) :
    let a := (swaps J.layout.m)[k]
    let b := bitrev J.layout.m a
    Holds s (J.layout.data a) (sample J.x a) (sample J.y a) ∧
    Holds s (J.layout.data b) (sample J.x b) (sample J.y b) := by
  obtain ⟨ea, eb, _⟩ := swap_pair hk
  exact ⟨by simpa only [ea] using h.data _ (swap_lt hk).1,
    by simpa only [eb] using h.data _ (bitrev_lt J.layout.m (swaps J.layout.m)[k])⟩

theorem Permuted.advance (h : Permuted J k s) (hk : k < (swaps J.layout.m).length) :
    let a := (swaps J.layout.m)[k]
    Permuted J (k + 1) (J.exchanged s a (bitrev J.layout.m a)) := by
  let a := (swaps J.layout.m)[k]
  let b := bitrev J.layout.m a
  obtain ⟨ha, ab⟩ := swap_lt hk
  have hb := bitrev_lt J.layout.m a
  obtain ⟨_, _, ea, eb⟩ := swap_pair hk
  obtain ⟨left, right⟩ := h.before hk
  have rc := right.room
  refine ⟨(h.toStable.put ha _ _).put hb _ _, ?_⟩
  intro i hi
  by_cases ia : i = a
  · subst i
    rw [ea]
    exact (put_here _ _ _ (Layout.room ha) left.room).put_away _ _
      (Layout.room ha) (Layout.room hb) (Layout.diff ha hb ab.ne)
  by_cases ib : i = b
  · subst i
    rw [eb]
    exact put_here _ _ _ (Layout.room hb) rc
  rw [swap_other hk hi ia ib]
  exact ((h.data i hi).put_away _ _ (Layout.room hi) (Layout.room ha)
    (Layout.diff hi ha ia)).put_away _ _ (Layout.room hi) (Layout.room hb) (Layout.diff hi hb ib)

def Plan.job (A : Plan) (s₀ : Store α) (x y : Array Float) : Job α :=
  ⟨A.toLayout, s₀, x, y, table A.m⟩

def Plan.swapLocals (A : Plan) (k : Nat) (r : Scratch) :=
  frame (u A.base) (u A.phase) A.len (A.ptr k) A.stop r

def Plan.Inv (A : Plan) (s₀ : Store α) (x y : Array Float) (k : Nat) (s : Store α) (l : Locals) :=
  Permuted (A.job s₀ x y) k s ∧ ∃ r, l = A.swapLocals k r

theorem swap_step (sch : A.Schedule s₀) (hk : k < A.count) (r : Scratch)
    (h : Permuted (A.job s₀ x y) k s) :
    wp m swap (Next (A.Inv s₀ x y) (k + 1) A.count) s (A.swapLocals k r) env := by
  have records := Plan.records sch h.toFrame hk
  obtain ⟨left, right⟩ := h.before hk
  apply wp_swap records left right
  rw [A.next]
  apply wp_continue (l := frame _ _ _ _ _ _) (A.past hk) hk rfl
  exact ⟨h.advance hk, _, rfl⟩

theorem wp_permute (sch : A.Schedule s₀) (rows : Rows A.toLayout s₀ x y)
    (tab : Table A.toLayout s₀ (table A.m))
    (done : ∀ last r, Permuted (A.job s₀ x y) A.count last →
      wp m invoke Q last (A.swapLocals A.count r) env) :
    wp m transform.body Q s₀ (transform.toLocals A.args) env := by
  have initial : Permuted (A.job s₀ x y) 0 s₀ := by
    refine ⟨⟨⟨rfl, rfl, fun _ _ => rfl⟩, tab⟩, fun i hi => ?_⟩
    rw [from_zero]
    exact rows i hi
  apply wp_transform
  rw [← A.first]
  by_cases more : 0 < A.count
  · rw [ite_eq_left ((A.past more.le).mpr more)]
    apply counted (A.Inv s₀ x y) more rfl
    · exact ⟨initial, _, rfl⟩
    · rintro k last loc hk ⟨h, r, rfl⟩
      exact swap_step sch hk r h
    · rintro last loc ⟨h, r, rfl⟩
      apply wp_nil.mpr
      exact done last r h
  · have zero : A.count = 0 := by omega
    rw [ite_eq_right (mt (A.past (Nat.zero_le _)).mp more)]
    apply wp_nil.mpr
    have h := done s₀ ⟨.i32 0, .i32 0, .v128 0, .v128 0, .v128 0, .v128 0⟩ (zero.symm ▸ initial)
    rw [zero] at h
    exact h

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft

def Ready (A : Plan) (s : Store α) (x y : Array Float) : Prop :=
  Rows A.toLayout s x y ∧ Table A.toLayout s (table A.m) ∧ A.Schedule s

def Fits (A : Plan) (x : Array Float) : Prop :=
  x.size = 2 * 2 ^ A.m ∧ massOk x 0 x.size.toUInt64 = true

def Accurate (A : Plan) (x : Array Float) : Prop :=
  ∀ k < 2 ^ A.m, ApproxAt (fft x) k (Exact.fft A.m (sig x) k) (radius x A.m)

def Result (A : Plan) (s last : Store α) (x y : Array Float) (vs : List Value) : Prop :=
  Frame A.toLayout s last ∧ Ready A last (fft x) (fft y) ∧ vs = [] ∧
  Accurate A x ∧ Accurate A y

theorem transform_core {m : Wasm.Module} (code : HasStages m)
    (entry : m.funcs[2]? = some transform) {α : Type} (env : HostEnv α) {A : Plan} {s : Store α} {x y : Array Float}
    (ready : Ready A s x y) :
    Runs false env m 2 s A.args.reverse
      (fun last vs => Frame A.toLayout s last ∧ Ready A last (core x A.m) (core y A.m) ∧ vs = []) := by
  apply Runs.of_wp_entry_for (f := transform) (by simpa [code.imports] using entry) _
    (by simp [code.imports])
  show wp m transform.body _ s (transform.toLocals A.args) env
  apply wp_permute ready.2.2 ready.1 ready.2.1
  intro st r h
  have run := stages_core code env A.toLayout x y h.finish h.phases
  apply wp_invoke run
  rintro last vs ⟨frame, tab, rfl, output⟩
  have same := h.toFrame.trans frame
  exact ⟨same, ⟨output, tab, Plan.preserved ready.2.2 same⟩, rfl⟩

theorem transform_at {m : Wasm.Module} (code : HasStages m)
    (entry : m.funcs[2]? = some transform) {α : Type} (env : HostEnv α) {A : Plan} {s : Store α} {x y : Array Float}
    (sx : Fits A x) (sy : Fits A y) (ready : Ready A s x y) :
    Runs false env m 2 s A.args.reverse (fun last => Result A s last x y) := by
  have size : A.m ≤ 28 := by have := A.small; omega
  have eqx : fft x = core x A.m := fft_eq_bufs x A.m sx.1 (by omega) sx.2
  have eqy : fft y = core y A.m := fft_eq_bufs y A.m sy.1 (by omega) sy.2
  apply (transform_core code entry env ready).mono
  rintro last vs ⟨same, ⟨output, tab, sch⟩, rfl⟩
  refine ⟨same, ⟨?_, tab, sch⟩, rfl,
    fft_radius x A.m sx.1 size sx.2, fft_radius y A.m sy.1 size sy.2⟩
  rwa [eqx, eqy]

end FftVector
