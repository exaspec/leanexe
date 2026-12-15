module

public import TestSupport.RV32.SramParts

@[expose] public section

/-!
Check a large generated function in consecutive pieces. The last piece includes everything
after its starting offset, so an extra instruction would fail its length check.
-/

namespace TestSupport.RV32.StepParts

open LeanExe.RV32 LeanExe.FileNat

theorem frame_eq (a b : Frame) (hp : a.params = b.params) (ho : a.out = b.out)
    (hn : a.named = b.named) (hh : a.height = b.height) : a = b := by
  cases a; cases b; simp_all

def piece (g : GenM (List Instr)) (a k : Nat) : GenM (List Instr) := do
  let words ← g
  pure ((words.drop a).take k)

def suffix (g : GenM (List Instr)) (a : Nat) : GenM (List Instr) := do
  let words ← g
  pure (words.drop a)

theorem join {g : GenM (List Instr)} {n o a k r : Nat}
    (h : sliceOk (piece g a k) n (o + 4 * a) (4 * k) = true)
    (t : sliceOk (suffix g (a + k)) n (o + 4 * (a + k)) (4 * r) = true) :
    sliceOk (suffix g a) n (o + 4 * a) (4 * (k + r)) = true := by
  cases g with
  | error e => cases h
  | ok xs =>
    obtain ⟨ys, he, hl, hy⟩ := sliceOk_ok h
    obtain ⟨zs, hf, hm, hz⟩ := sliceOk_ok t
    change Except.ok (ε := String) ((xs.drop a).take k) = _ at he
    change Except.ok (ε := String) (xs.drop (a + k)) = _ at hf
    have hx : xs.drop a = ys ++ zs := by
      rw [← Except.ok.inj he, ← Except.ok.inj hf, ← List.drop_drop, List.take_append_drop]
    have hlen : (imageBytes (ys ++ zs)).length = 4 * (k + r) := by
      rw [imageBytes_append, List.length_append, hl, hm, Nat.mul_add]
    have hnum : natOfBytes (imageBytes (ys ++ zs)) =
        n / 256 ^ (o + 4 * a) % 256 ^ (4 * (k + r)) := by
      rw [← hlen, imageBytes_append]
      apply slice_append
      · rw [hl]; exact hy
      · rw [hl, hm, Nat.add_assoc, ← Nat.mul_add]; exact hz
    change sliceOk (.ok (xs.drop a)) _ _ _ = true
    rw [hx]
    rw [length_imageBytes] at hlen
    rw [natOfBytes_imageBytes] at hnum
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hlen, beq_iff_eq.mpr hnum⟩

theorem finish {g : GenM (List Instr)} {n o k : Nat}
    (h : sliceOk (suffix g 0) n (o + 4 * 0) (4 * k) = true) :
    sliceOk g n o (4 * k) = true := by
  have e : suffix g 0 = g := by cases g <;> rfl
  rw [e, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- A step is the first reached function. Its size calculation and its byte comparison
can be proved separately, with the same call table and entry address. -/
theorem step {m : Wasm.Module} {s0 : List UInt64} {base limit : UInt32}
    {b n o j len : Nat} {idx targets ns : List Nat} {f : Wasm.Function}
    (hf : (fnsOf m idx)[0]? = some (j, f)) (hn : ns[0]? = some len)
    (hs : functionSize (sigOf (tableOf targets
      (entriesOfSizes (after base (mainSize s0 b)) (fnsOf m idx) ns))) f = len)
    (hc : sliceOk (genFunction (tableOf targets
        (entriesOfSizes (after base (mainSize s0 b)) (fnsOf m idx) ns))
      (progShared (after (after base (mainSize s0 b)) ns.sum) 0 0 limit b none)
      (after base (mainSize s0 b)) f) n (o + 4 * mainSize s0 b) (4 * len) = true) :
    functionsPartOk m s0 base limit 0 0 b idx targets ns n o 0 1 = true := by
  rw [functionsPartOk_iff]
  intro i _ hi
  obtain rfl : i = 0 := by omega
  simp only [functionPartOk, hf, hn, List.take_zero, List.sum_nil, after_zero, Nat.add_zero,
    hs, beq_self_eq_true, Bool.true_and]
  exact hc

#print axioms frame_eq
#print axioms join
#print axioms finish
#print axioms step

end TestSupport.RV32.StepParts
