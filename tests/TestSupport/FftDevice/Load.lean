module

public import TestSupport.FftDevice.Addresses

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector Partition

def words (n : Nat) (z : Nat → C) : Array UInt64 := Array.ofFn fun i : Fin (2*n) =>
  let t := z (i.val / 2)
  (if i.val % 2 = 0 then t.1 else t.2).toBits

@[simp] theorem words_size (n : Nat) (z : Nat → C) : (words n z).size = 2*n := by simp [words]

theorem words_get {i n : Nat} (z : Nat → C) (h : i < n) :
    (words n z)[2*i]? = some (z i).1.toBits ∧
    (words n z)[2*i+1]? = some (z i).2.toBits := by
  constructor <;> rw [Array.getElem?_eq_getElem (by rw [words_size]; omega)] <;>
    simp only [words, Array.getElem_ofFn, show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
      show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega] <;> rfl

def buffers (n d j : Nat) (u tw : Nat → C) : List (Array UInt64) :=
  [words n u, words (n/2) tw, #[mask j, UInt64.ofNat (2^d)]]

def sizes (n : Nat) := [2*n, 2*(n/2), 2]

@[simp] theorem buffer_sizes (n d j : Nat) (u tw : Nat → C) :
    (buffers n d j u tw).map (·.size) = sizes n := by simp [buffers, sizes]

theorem load_runs {s : Shape} {l : Local} {n d j p q w : Nat} {u tw : Nat → C}
    (h : Addressed p q w l) (hr : l.returned = false)
    (sz : s.sizes = sizes n) (hp : p < n) (hq : q < n) (hw : w < n/2) (small : n ≤ 2^28) :
    Runs s (inputOracle (buffers n d j u tw)) l loadPair (Loaded p q (u p) (u q) (tw w)) := by
  have row : s.sizes[0]? = some (2*n) := by rw [sz]; rfl
  have tab : s.sizes[1]? = some (2*(n/2)) := by rw [sz]; rfl
  obtain ⟨p0,p1⟩ := aligned hp small
  obtain ⟨q0,q1⟩ := aligned hq small
  obtain ⟨w0,w1⟩ := aligned hw (by omega)
  obtain ⟨ar,ai⟩ := words_get u hp
  obtain ⟨br,bi⟩ := words_get u hq
  obtain ⟨tr,ti⟩ := words_get tw hw
  unfold loadPair
  refine Runs.next (Runs.load (v := (u p).1.toBits) hr h.a row p0 ?_ rfl) ?_
  · simp [inputOracle, buffers, ar]
  refine Runs.next (Runs.load (v := (u p).2.toBits) hr h.a row p1 ?_ rfl) ?_
  · simp [inputOracle, buffers, ai]
  refine Runs.next (Runs.load (v := (u q).1.toBits) hr h.b row q0 ?_ rfl) ?_
  · simp [inputOracle, buffers, br]
  refine Runs.next (Runs.load (v := (u q).2.toBits) hr h.b row q1 ?_ rfl) ?_
  · simp [inputOracle, buffers, bi]
  refine Runs.next (Runs.load (v := (tw w).1.toBits) hr h.t tab w0 ?_ rfl) ?_
  · simp [inputOracle, buffers, tr]
  refine Runs.next (Runs.load (v := (tw w).2.toBits) hr h.t tab w1 ?_ rfl) ?_
  · simp [inputOracle, buffers, ti]
  exact Runs.nil hr ⟨⟨h.first,h.second⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms load_runs

end Library.Numerics.Fourier.Fft.Radix
