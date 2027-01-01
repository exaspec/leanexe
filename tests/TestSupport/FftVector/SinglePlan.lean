module

public import TestSupport.FftVector.Join
public import TestSupport.FftVector.Setup

@[expose] public section

/-! The plan appends the last stage's coefficients to the half-size plan. -/

namespace FftVector.Single

open Wasm LeanExe.ProofKit.Memory Library.Numerics.Fourier.Fft

def bytes (A : Plan) := A.stop.toNat + 16 * 2 ^ A.m

structure FitsPlan (A : Plan) : Prop where
  packed : A.Packed
  limit : bytes A < 2 ^ 32

theorem footprint (m : Nat) (hm : m ≤ 26) :
    bytes (Plan.contiguous m hm) ≤ 64 + 60 * 2 ^ m := by
  have := (Plan.bytes m hm).2
  change (Plan.contiguous m hm).stop.toNat + 16 * 2 ^ m ≤ _
  omega

theorem contiguous (m : Nat) (hm : m ≤ 26) : FitsPlan (Plan.contiguous m hm) := by
  have := footprint m hm
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hm
  exact ⟨Plan.contiguous_packed m hm, by omega⟩

def phase (A : Plan) (i : Nat) := u (A.stop.toNat + 16 * i)

def Coefficients (A : Plan) (s : Store α) :=
  ∀ i < 2 ^ A.m, Factor s (phase A i) (table (A.m + 1))[i]!

def Installed (A : Plan) (s : Store α) := A.Installed s ∧ Coefficients A s

def byteAt (tw : Array C) (i : Nat) : UInt8 :=
  let t := tw[i / 16]!
  Image.octet (if i % 16 < 8 then t.1 else t.2).toBits (i % 8)

def payload (A : Plan) := Image.ofBytes (16 * 2 ^ A.m) (byteAt (table (A.m + 1)))

def install (A : Plan) (s : Store α) := A.install (Image.load (payload A) A.stop.toNat s)

def load (A : Plan) (xs : Array Float) (s : Store α) :=
  A.loadRows (parity xs A.m 0) (parity xs A.m 1) s

def Loaded (A : Plan) (s : Store α) (xs : Array Float) :=
  Ready A s (parity xs A.m 0) (parity xs A.m 1) ∧ Coefficients A s

variable {α : Type} {A : Plan} {s last : Store α} {i start stop : Nat}

theorem FitsPlan.base (h : FitsPlan A) : A.base + 32 * 2 ^ A.m ≤ A.stop.toNat := by
  have := Plan.payload_end h.packed
  have := h.packed.1
  omega

theorem FitsPlan.index (h : FitsPlan A) (hi : i < 2 ^ A.m) :
    (phase A i).toNat = A.stop.toNat + 16 * i ∧ (phase A i + 8).toNat = A.stop.toNat + 16 * i + 8 := by
  have lim := h.limit
  unfold bytes at lim
  have idx : (phase A i).toNat = A.stop.toNat + 16 * i := nat_u (by omega)
  refine ⟨idx, ?_⟩
  simp only [UInt32.toNat_add, UInt32.reduceToNat, idx]
  omega

theorem Coefficients.keep (c : Coefficients A s) (h : FitsPlan A) (w : WritesRange s last start stop)
    (bound : stop ≤ A.stop.toNat) : Coefficients A last := by
  intro i hi
  obtain ⟨p, q⟩ := h.index hi
  have f := c i hi
  exact ⟨w.2.1.symm ▸ f.room, (w.read64 _ (by omega)).trans f.real, (w.read64 _ (by omega)).trans f.imag⟩

theorem installed (h : FitsPlan A) (fit : bytes A ≤ s.mem.pages * 65536) :
    WritesRange s (install A s) A.phase (bytes A) ∧ Installed A (install A s) := by
  let init := Image.load (payload A) A.stop.toNat s
  have w : WritesRange s init A.stop.toNat (bytes A) := Image.frame _ _ _ _
  have end' := Plan.payload_end h.packed
  unfold bytes at fit
  obtain ⟨frame, base⟩ := Plan.installed (s := init) h.packed (by rw [w.2.1]; omega)
  refine ⟨(w.mono (by omega) le_rfl).trans (frame.mono le_rfl (by unfold bytes; omega)), base,
    Coefficients.keep (s := init) ?_ h frame le_rfl⟩
  intro i hi
  obtain ⟨p, q⟩ := h.index hi
  refine ⟨by rw [w.2.1]; omega, ?_, ?_⟩
  · apply Image.word64 (by omega) (by omega)
    intro j hj
    simp only [byteAt, show ((phase A i).toNat + j - A.stop.toNat) / 16 = i by omega,
      ite_eq_left (show ((phase A i).toNat + j - A.stop.toNat) % 16 < 8 by omega),
      show ((phase A i).toNat + j - A.stop.toNat) % 8 = j by omega]
  · apply Image.word64 (by omega) (by omega)
    intro j hj
    simp only [byteAt, show ((phase A i + 8).toNat + j - A.stop.toNat) / 16 = i by omega,
      ite_eq_right (show ¬ ((phase A i + 8).toNat + j - A.stop.toNat) % 16 < 8 by omega),
      show ((phase A i + 8).toNat + j - A.stop.toNat) % 8 = j by omega]

theorem load_ready (h : FitsPlan A) (ready : Installed A s) (xs : Array Float) :
    Frame A.toLayout s (load A xs s) ∧ Loaded A (load A xs s) xs :=
  let r := Plan.load_ready ready.1 (parity xs A.m 0) (parity xs A.m 1)
  ⟨r.1, r.2, ready.2.keep h r.1 h.base⟩

end FftVector.Single
