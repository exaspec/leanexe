module

public import TestSupport.FftVector.Plan

@[expose] public section

/-! The plan bytes contain the shared twiddle table followed by pairs of absolute addresses to exchange. -/

namespace FftVector.Image

open Wasm LeanExe.ProofKit.Memory

def ofBytes (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => f i.val⟩

def load (b : ByteArray) (p : Nat) (s : Store α) : Store α :=
  {s with mem := {s.mem with bytes := fun i =>
    if p ≤ i ∧ i < p + b.size then b[i - p]! else s.mem.bytes i}}

variable {α : Type} {p n : Nat} {s : Store α} {f : Nat → UInt8} {a : UInt32}

theorem size (n : Nat) (f : Nat → UInt8) : (ofBytes n f).size = n := by
  simp [ofBytes, ByteArray.size]

theorem frame (s : Store α) (p n : Nat) (f : Nat → UInt8) :
    WritesRange s (load (ofBytes n f) p s) p (p + n) := by
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  simp only [load, size, ite_eq_right (show ¬(p ≤ i ∧ i < p + n) by omega)]

theorem byte {i : Nat} (lo : p ≤ i) (hi : i < p + n) :
    (load (ofBytes n f) p s).mem.bytes i = f (i - p) := by
  have bound : i - p < (ofBytes n f).size := by rw [size]; omega
  simp only [load, ite_eq_left (show p ≤ i ∧ i < p + (ofBytes n f).size by rw [size]; omega),
    getElem!_pos (ofBytes n f) (i - p) bound]
  change (Array.ofFn (n := n) fun j => f j.val)[i - p]'(by simp; omega) = _
  simp

def octet (w : UInt64) (i : Nat) := (w >>> (8 * i).toUInt64).toUInt8

def octet32 (w : UInt32) (i : Nat) := (w >>> (8 * i).toUInt32).toUInt8

private theorem mask (x : UInt8) : x &&& 255 = x := UInt8.and_neg_one

theorem word64 {w : UInt64} (lo : p ≤ a.toNat) (hi : a.toNat + 8 ≤ p + n)
    (parts : ∀ j < 8, f (a.toNat + j - p) = octet w j) :
    (load (ofBytes n f) p s).mem.read64 a = w := by
  refine (read64_congr (m2 := s.mem.write64 a w) a ?_).trans (read64_write64 _ _ _)
  intro j hj
  rw [byte (by omega) (by omega), parts j hj]
  interval_cases j <;> simp [octet, Mem.write64, UInt64.toUInt8_and, mask]

theorem word32 {w : UInt32} (lo : p ≤ a.toNat) (hi : a.toNat + 4 ≤ p + n)
    (parts : ∀ j < 4, f (a.toNat + j - p) = octet32 w j) :
    (load (ofBytes n f) p s).mem.read32 a = w := by
  refine (Verified.Wasi.read32_congr (second := s.mem.write32 a w) a ?_).trans
    (Verified.Wasi.read32_write32 _ _ _)
  intro j hj
  rw [byte (by omega) (by omega), parts j hj]
  interval_cases j <;> simp [octet32, Mem.write32, UInt32.toUInt8_and, mask]

end FftVector.Image

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open LeanExe.ProofKit.Memory
open Library.Numerics.Fourier.Fft.Exact

namespace Plan

def contiguous (m : Nat) (hm : m ≤ 26) : Plan :=
  have bound : 2 ^ m ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hm
  have count : (swaps m).length ≤ 2 ^ m := by
    unfold swaps
    exact List.length_filter_le _ _ |>.trans_eq List.length_range
  { base := 64
    phase := 64 + 32 * 2 ^ m
    start := 64 + 32 * 2 ^ m + 16 * (2 ^ m / 2)
    m := m
    cap := by omega
    endPhase := by omega
    split := .inl le_rfl
    limit := by omega
    apart := .inl (by omega) }

def Packed (A : Plan) : Prop :=
  A.phase = A.base + 32 * 2 ^ A.m ∧ A.start = A.phase + 16 * (2 ^ A.m / 2)

theorem contiguous_packed (m : Nat) (hm : m ≤ 26) : (contiguous m hm).Packed := ⟨rfl, rfl⟩

def Installed (A : Plan) (s : Store α) : Prop :=
  A.base + 32 * 2 ^ A.m ≤ s.mem.pages * 65536 ∧
  Table A.toLayout s (table A.m) ∧ A.Schedule s

variable {α : Type} {A : Plan} {s : Store α}

def byteWith (A : Plan) (tw : Array C) (ids : Array Nat) (rev : Nat → Nat)
    (tableBytes i : Nat) : UInt8 :=
  if i < tableBytes then
    let t := tw[i / 16]!
    Image.octet (if i % 16 < 8 then t.1 else t.2).toBits (i % 8)
  else
    let k := i - tableBytes
    let a := ids[k / 8]!
    Image.octet32 (A.data (if k % 8 < 4 then a else rev a)) (k % 4)

def byteAt (A : Plan) (tw : Array C) (ids : Array Nat) (i : Nat) : UInt8 :=
  A.byteWith tw ids (bitrev A.m) (16 * (2 ^ A.m / 2)) i

def payload (A : Plan) := Image.ofBytes (16 * (2 ^ A.m / 2) + 8 * A.count)
  (A.byteAt (table A.m) (swaps A.m).toArray)

def install (A : Plan) (s : Store α) := Image.load A.payload A.phase s

theorem payload_end (hp : A.Packed) : A.phase + A.payload.size = A.stop.toNat := by
  have := hp.2
  rw [payload, Image.size, stop, ptr_nat le_rfl]
  omega

theorem installed (hp : A.Packed) (fit : A.stop.toNat ≤ s.mem.pages * 65536) :
    WritesRange s (A.install s) A.phase A.stop.toNat ∧ A.Installed (A.install s) := by
  obtain ⟨base, start⟩ := hp
  have last : A.stop.toNat = A.start + 8 * A.count := ptr_nat le_rfl
  have total : A.stop.toNat = A.phase + (16 * (2 ^ A.m / 2) + 8 * A.count) := by omega
  refine ⟨total.symm ▸ Image.frame s _ _ _, ?_, ?_, ?_⟩
  · change A.base + 32 * 2 ^ A.m ≤ s.mem.pages * 65536
    omega
  · intro i hi
    have a := Layout.coefIndex hi.le
    have b : (A.coef i + 8).toNat = A.phase + 16 * i + 8 := by
      have := A.endPhase
      simp only [UInt32.toNat_add, UInt32.reduceToNat, a]
      omega
    refine ⟨?_, ?_, ?_⟩
    · change (A.coef i).toNat + 16 ≤ s.mem.pages * 65536
      omega
    · apply Image.word64 (by omega) (by omega)
      intro j hj
      simp only [byteAt, byteWith, ite_eq_left (show (A.coef i).toNat + j - A.phase < 16 * (2 ^ A.m / 2)
          by omega), show ((A.coef i).toNat + j - A.phase) / 16 = i by omega,
        ite_eq_left (show ((A.coef i).toNat + j - A.phase) % 16 < 8 by omega),
        show ((A.coef i).toNat + j - A.phase) % 8 = j by omega]
    · apply Image.word64 (by omega) (by omega)
      intro j hj
      simp only [byteAt, byteWith, ite_eq_left (show (A.coef i + 8).toNat + j - A.phase < 16 * (2 ^ A.m / 2)
          by omega), show ((A.coef i + 8).toNat + j - A.phase) / 16 = i by omega,
        ite_eq_right (show ¬ ((A.coef i + 8).toNat + j - A.phase) % 16 < 8 by omega),
        show ((A.coef i + 8).toNat + j - A.phase) % 8 = j by omega]
  · intro i hi
    have a := ptr_nat hi.le
    have b : (A.ptr i + 4).toNat = A.start + 8 * i + 4 := by
      have := A.limit
      simp only [UInt32.toNat_add, UInt32.reduceToNat, a]
      unfold count at hi
      omega
    have idx : (swaps A.m).toArray[i]! = (swaps A.m)[i] := by
      simp only [getElem!_pos (swaps A.m).toArray i (by simpa [count] using hi),
        List.getElem_toArray]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · change (A.ptr i).toNat + 8 ≤ s.mem.pages * 65536
      omega
    · apply Image.word32 (by omega) (by omega)
      intro j hj
      simp only [byteAt, byteWith,
        ite_eq_right (show ¬ (A.ptr i).toNat + j - A.phase < 16 * (2 ^ A.m / 2) by omega),
        show (A.ptr i).toNat + j - A.phase - 16 * (2 ^ A.m / 2) = 8 * i + j by omega,
        show (8 * i + j) / 8 = i by omega, idx,
        ite_eq_left (show (8 * i + j) % 8 < 4 by omega), show (8 * i + j) % 4 = j by omega]
    · apply Image.word32 (by omega) (by omega)
      intro j hj
      simp only [byteAt, byteWith,
        ite_eq_right (show ¬ (A.ptr i + 4).toNat + j - A.phase < 16 * (2 ^ A.m / 2) by omega),
        show (A.ptr i + 4).toNat + j - A.phase - 16 * (2 ^ A.m / 2) = 8 * i + 4 + j by omega,
        show (8 * i + 4 + j) / 8 = i by omega, idx,
        ite_eq_right (show ¬ (8 * i + 4 + j) % 8 < 4 by omega),
        show (8 * i + 4 + j) % 4 = j by omega]

end Plan
end FftVector
