module

public import TestSupport.FftVector.SinglePlan

@[expose] public section

/-! The host reverses two fields of each index by lookup and writes the plan into a preallocated array. -/

namespace FftVector.Prepare

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Exact

theorem bitrev_split (a b i : Nat) :
    bitrev (a + b) i = 2 ^ b * bitrev a i + bitrev b (i / 2 ^ a) := by
  induction b with
  | zero => simp [bitrev]
  | succ b ih =>
    rw [← Nat.add_assoc, bitrev, ih, bitrev, Nat.div_div_eq_div_mul, pow_add, pow_succ]
    ring

def indices (m : Nat) := Array.ofFn fun i : Fin (2 ^ m) => bitrev m i.val

theorem indices_get (m i : Nat) : (indices m)[i % (2 ^ m)]! = bitrev m i := by
  have hi : i % (2 ^ m) < (indices m).size := by
    simp only [indices, Array.size_ofFn]
    exact Nat.mod_lt _ (by positivity)
  rw [getElem!_pos (indices m) _ hi]
  simp only [indices, Array.getElem_ofFn]
  have h := bitrev_add_mul_pow m (i % (2 ^ m)) (i / (2 ^ m))
  rw [Nat.mul_comm (i / (2 ^ m)), Nat.mod_add_div] at h
  exact h.symm

def combine (l r : Nat) (x y : Array Nat) (i : Nat) :=
  r * x[i % l]! + y[i / l % r]!

theorem combine_eq (a b : Nat) :
    combine (2 ^ a) (2 ^ b) (indices a) (indices b) = bitrev (a + b) := by
  funext i
  rw [combine, indices_get, indices_get, bitrev_split]

def bytesOf (n : Nat) (f : Nat → UInt8) : ByteArray :=
  n.fold (fun i _ xs => xs.push (f i)) (ByteArray.emptyWithCapacity n)

theorem bytesOf_eq (n : Nat) (f : Nat → UInt8) : bytesOf n f = Image.ofBytes n f := by
  have eq (k : Nat) : k.fold (fun i _ xs => xs.push (f i)) (ByteArray.emptyWithCapacity n)
      = Image.ofBytes k f := by
    induction k with
    | zero =>
      rw [Nat.fold_zero, Image.ofBytes, Array.ofFn_zero]
      rfl
    | succ k ih =>
      rw [Nat.fold_succ, ih]
      unfold Image.ofBytes
      rw [Array.ofFn_succ]
      rfl
  exact eq n

def indexed (p : Plan) (rev : Nat → Nat) : ByteArray :=
  let ids := (Array.range (2 ^ p.m)).filter fun i => decide (i < rev i)
  let bytes := 16 * (2 ^ p.m / 2)
  bytesOf (bytes + 8 * ids.size) (p.byteWith (table p.m) ids rev bytes)

def payload (p : Plan) : ByteArray :=
  let a := p.m / 2
  let b := p.m - a
  indexed p (combine (2 ^ a) (2 ^ b) (indices a) (indices b))

theorem payload_eq (p : Plan) : payload p = p.payload := by
  have idx : ((Array.range (2 ^ p.m)).filter fun i => decide (i < bitrev p.m i)) =
      (swaps p.m).toArray := by
    apply Array.toList_inj.mp
    simp [swaps]
  dsimp only [payload]
  rw [combine_eq, Nat.add_sub_of_le (Nat.div_le_self p.m 2)]
  simp only [indexed, idx, List.size_toArray, bytesOf_eq]
  rfl

def finalTable (p : Plan) :=
  bytesOf (16 * 2 ^ p.m) (Single.byteAt (table (p.m + 1)))

theorem finalTable_eq (p : Plan) : finalTable p = Single.payload p := bytesOf_eq _ _

def count (p : Plan) := (2 ^ p.m - 2 ^ ((p.m + 1) / 2)) / 2

theorem count_eq (p : Plan) : count p = p.count := (swaps_length p.m).symm

def stop (p : Plan) := (p.ptr (count p)).toNat

theorem stop_eq (p : Plan) : stop p = p.stop.toNat := by rw [stop, count_eq]; rfl

def bytes (p : Plan) := stop p + 16 * 2 ^ p.m

theorem bytes_eq (p : Plan) : bytes p = Single.bytes p := by rw [bytes, stop_eq]; rfl

#print axioms payload_eq
#print axioms finalTable_eq
#print axioms bytes_eq

end FftVector.Prepare
