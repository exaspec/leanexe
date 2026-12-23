module

public import DirectX86.Budget
public import DirectX86.FunctionCheck

/-! The same charge occurs at admission and refund. The stack adjustment
agrees at both ends, and the initial comparison executes in Rattle. -/

@[expose] public section

namespace LeanExe.X86.Native
open Wasm

structure FrameContract (fn : Function) (extra size charge : Nat)
    (guardBytes reserve restore : List UInt8) : Prop where
  alignment : size % 16 = 8
  capacity : 8 * (fn.params.length + fn.locals.length + fn.results.length) ≤ size
  accounts : charge = size + 24 + 8 * extra
  bounded : charge < 2^31
  admission : Budget.Guards charge (guardBytes.map UInt8.toBitVec)
  allocation : reserve = reserveBytes size
  refund : restore = restoreBytes charge size
  encodings : frameOps size charge = true

theorem frameContract {fn : Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8}
    (h : checkFrame fn extra size charge guardBytes reserve restore = true) :
    FrameContract fn extra size charge guardBytes reserve restore := by
  simp only [checkFrame, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨align, cap⟩, amount⟩, ok⟩, alloc⟩, back⟩, ops⟩ := h
  refine ⟨align, cap, amount, ?_, Budget.guards ok, alloc, back, ops⟩
  simp only [Budget.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1

def Framed (entries : Array Nat) (text : List UInt8) (idx : Nat) (fn : Function)
    (extra : Nat) : Prop :=
  ∃ start size charge, entries[idx]? = some start ∧
    let stop := entries[idx+1]?.getD text.length
    start + 59 ≤ stop ∧ stop ≤ text.length ∧
      FrameContract fn extra size charge ((text.drop start).take 17)
        ((text.drop (start + 17)).take 21) ((text.drop (stop - 21)).take 21)

theorem Image.framed {image : Image} {idx : Nat} {fn : Function} {extra : Nat}
    (h : image.frameOK idx fn extra = true) :
    Framed image.entries image.code.data.toList idx fn extra := by
  unfold Image.frameOK at h
  split at h
  next => contradiction
  next start entry =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop] at h
    let stop := image.entries[idx+1]?.getD image.code.size
    have fits : start + 59 ≤ stop := h.1.1
    rw [show start + 17 - start = 17 by omega,
        show start + 38 - (start + 17) = 21 by omega,
        show stop - (stop - 21) = 21 by omega] at h
    unfold Framed
    rw [Array.length_toList]
    exact ⟨_, _, _, entry, fits, h.1.2, frameContract h.2⟩

theorem Object.compiled_frames {src obj : ByteArray} {m : Module}
    (hd : Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image, compile m = .ok image ∧
      let text := (obj.data.toList.drop 64).take image.code.size
      ∀ i fn, m.funcs[i]? = some fn →
        let idx := m.imports.length + i
        Framed image.entries text idx fn (extraWords m idx fn) := by
  obtain ⟨image, _, hi, _, _, textEq, _⟩ := compiled_payload hd hc
  refine ⟨image, hi, ?_⟩
  rw [textEq]
  intro text i fn atFn
  exact Image.framed (compile_function hi atFn).1

#print axioms Object.compiled_frames

end LeanExe.X86.Native
