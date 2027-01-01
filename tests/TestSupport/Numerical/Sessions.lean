module

public import TestSupport.Numerical.Resident
public import TestSupport.FftExtended.Hold

@[expose] public section

open Verified.Examples.HostArrays (memoryCap_congr)
open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Library.Numerics.Fourier.Fft.Held (input)

namespace Performance.Numerical.Resident

/-- Each call consumes the latest output buffer.  Its returned pointer
and the three borrowed inputs remain usable on the next call. -/
def Calls (env : HostEnv Unit) (m : Module) (idx : Nat) (a w c k : UInt64) (tag : Value)
    (x y b answer : Vec) (bound : Nat) :
    Nat → UInt64 → Vec → Heap → Store Unit → Prop
  | 0, d, z, h, s =>
      State h s a w c d x y b z ∧ h.top.toNat ≤ bound
  | n+1, d, z, h, s =>
      State h s a w c d x y b z ∧ h.top.toNat ≤ bound ∧
      Runs false env m idx s (parameters a w c k tag d).reverse
        fun final out => ∃ last : Heap, ∃ q, out = [.i64 q] ∧ last.top.toNat ≤ h.top.toNat ∧
          Calls env m idx a w c k tag x y b answer bound n q answer last final

variable {α : Type} [Scalar α] {v : α} {tag : Value} {x y b answer : Vec}
  {a w c k d : UInt64} {m : Module} {idx : Nat} {env : HostEnv Unit}

theorem calls {f : Params α → Vec} (call : Satisfies m idx f)
    (hv : Scalar.values v = [tag]) (result : ∀ z : Vec, z.size = answer.size →
      f (x, y, b, k, v, ⟨z⟩) = answer) (bound count : Nat) {h : Heap} {s : Store Unit} {z : Vec}
    (t : State h s a w c d x y b z) (size : z.size = answer.size)
    (top : h.top.toNat ≤ bound) (cap : s.memoryCap m 0 ≤ 65535)
    (space : bound ≤ 65536 * s.memoryCap m 0) :
    Calls env m idx a w c k tag x y b answer bound count d z h s := by
  induction count generalizing h s d z with
  | zero => exact ⟨t, top⟩
  | succ n ih =>
    rw [Calls]
    refine ⟨t, top, (invoke call t hv cap (by unfold Heap.Within; omega) (result z size)).mono ?_⟩
    rintro final out ⟨last, q, ret, held, growth, caps⟩
    exact ⟨last, q, ret, growth, ih held rfl (growth.trans top) (memoryCap_le_of_caps caps cap)
      (by rw [memoryCap_congr caps]; exact space)⟩

def Session (m : Module) (idx : Nat) (x y b z : Vec) (k : UInt64) (tag : Value)
    (answer : Vec) : Prop :=
  ∀ env : HostEnv Unit, Batch.Load m env (inputs x y b) (initialHeap []) m.initialStore
    fun before loaded ps =>
      Batch.Load m env [words z] before loaded fun start s ds =>
        ∃ a w c d : UInt64, ps = [.i64 a, .i64 w, .i64 c] ∧ ds = [.i64 d] ∧
          ∀ n, Calls env m idx a w c k tag x y b answer (limit x y b z.size 1) n d z start s

theorem session {bytes : ByteArray} (file : Artifact reuse.module m bytes)
    {f : Params α → Vec} (call : Satisfies m idx f)
    (hv : Scalar.values v = [tag]) (result : ∀ z : Vec, z.size = answer.size →
      f (x, y, b, k, v, ⟨z⟩) = answer) {z : Vec} (size : z.size = answer.size)
    (fits : limit x y b z.size 1 ≤ 65536 * 65535) :
    Session m idx x y b z k tag answer := by
  have eq := file.equivalent
  have rt : Verified.Runtime reuse.module := ⟨rfl, rfl, rfl, rfl⟩
  have ready : Ready reuse.module [] (initialHeap []) reuse.module.initialStore :=
    Ready.initial rfl reuse.initial
  have cap : (m.initialStore : Store Unit).memoryCap m 0 = 65535 := by
    have capTransfer (s : Store Unit) : s.memoryCap m 0 = s.memoryCap reuse.module 0 := by
      rw [← eq.metadata]; rfl
    rw [capTransfer, ← eq.initialStore]
    exact (show (reuse.module.initialStore : Store Unit).memoryCap reuse.module 0 = 65535 by decide +kernel)
  have room : limit x y b z.size 1 ≤ 65536 * (m.initialStore : Store Unit).memoryCap m 0 := by
    rw [cap]; exact fits
  have sz : (initialHeap []).top.toNat + Batch.charge (inputs x y b) + (8 * (words z).size + 56) ≤
      limit x y b z.size 1 := by
    rw [show (initialHeap []).top.toNat = 4096 from rfl, Nat.add_assoc, words, Array.size_map]
    simpa using within x y b z.size 1
  intro env
  have start : (initialHeap []).At m.initialStore := by rw [← eq.initialStore]; exact ready.1
  apply Batch.load eq rt env _ _ _ start cap.le (by unfold Heap.Within; omega)
  intro before loaded ps ok caps top _ placed
  have cap' : loaded.memoryCap m 0 = 65535 := (memoryCap_congr caps m 0).trans cap
  apply input eq rt env _ ok cap'.le (by unfold Heap.Within; rw [cap']; omega)
  intro dest freshDest growth
  simp only [inputs, Batch.placed] at placed
  obtain ⟨a, _, rfl, hx, w, _, rfl, hy, c, _, rfl, hb, rfl⟩ := placed
  refine ⟨a, w, c, dest.ptr, rfl, rfl, fun n => calls call hv result _ n
    ⟨freshDest.at_, fresh hx freshDest, fresh hy freshDest, fresh hb freshDest, freshDest.owned⟩
    size (by omega) ?_ ?_⟩
  · rw [memoryCap_congr freshDest.caps, cap']
  · rw [memoryCap_congr freshDest.caps, cap']; exact fits

#print axioms calls
#print axioms session

end Performance.Numerical.Resident
