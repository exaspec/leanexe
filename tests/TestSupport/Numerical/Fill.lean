module

public import LeanExe.Dialect.Lemmas

@[expose] public section

namespace Performance

open LeanExe.Dialect

/-- Each component sees the same sequence of indices as its own fold. -/
theorem loop_pair {α β : Type} (n : UInt64) (a : α) (b : β)
    (f : UInt64 → α → α) (g : UInt64 → β → β) :
    LeanExe.loop n (a, b) (fun i s => (f i s.1, g i s.2)) =
      (LeanExe.loop n a f, LeanExe.loop n b g) := by
  unfold LeanExe.loop
  generalize n.toNat = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.fold_succ, Nat.fold_succ, Nat.fold_succ, ih]

variable {α : Type} [Inhabited α]

/-- A loop writes each output at a designated iteration.  An iteration may
write multiple elements.  The initial contents of the buffer are arbitrary. -/
theorem fill {steps n : UInt64} {dst : Array α} {step : UInt64 → Array α → Array α}
    {value : UInt64 → α} (owner : Nat → Nat) (size : dst.size = n.toNat)
    (covers : ∀ j < n.toNat, owner j < steps.toNat)
    (writes : ∀ i < steps.toNat, ∀ a : Array α, a.size = n.toNat →
      (step (UInt64.ofNat i) a).size = n.toNat ∧
      ∀ j < n.toNat, (step (UInt64.ofNat i) a)[j]! =
        if owner j = i then value (UInt64.ofNat j) else a[j]!) :
    LeanExe.loop steps dst step = LeanExe.build n value := by
  let I (k : Nat) (a : Array α) := a.size = n.toNat ∧
    ∀ j < n.toNat, owner j < k → a[j]! = value (UInt64.ofNat j)
  have done : I steps.toNat (LeanExe.loop steps dst step) := by
    refine loop_induction I ⟨size, by simp⟩ ?_
    intro i a hi h
    obtain ⟨sz, values⟩ := writes i hi a h.1
    refine ⟨sz, fun j hj lt => ?_⟩
    rw [values j hj]
    split
    · rfl
    · exact h.2 j hj (by omega)
  refine Array.ext (done.1.trans (build_size _ _).symm) ?_
  intro j hj hj'
  have lt := hj.trans_eq done.1
  have eq := (done.2 j lt (covers j lt)).trans (build_get (f := value) lt).symm
  rwa [getElem!_pos (LeanExe.loop steps dst step) j hj, getElem!_pos (LeanExe.build n value) j hj'] at eq

theorem read_update (a : Array α) (i : Nat) (x : α) {j : Nat} (hj : j < a.size) :
    (a.setIfInBounds i x)[j]! = if i = j then x else a[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_setIfInBounds hj, getElem!_pos a j hj]

theorem fill_one (n : UInt64) (dst : Array α) (value : UInt64 → α) (size : dst.size = n.toNat) :
    (LeanExe.loop n dst fun i a => a.setIfInBounds i.toNat (value i)) =
      LeanExe.build n value := by
  refine fill id size (fun _ hj => hj) ?_
  intro i hi a sz
  have idx : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hi.trans n.toNat_lt)]
  refine ⟨by simpa using sz, fun j hj => ?_⟩
  rw [read_update _ _ _ (by omega), idx]
  by_cases eq : i = j <;> simp [eq, Ne.symm]

theorem pairs (n : UInt64) : (n / 2 + n % 2).toNat = n.toNat / 2 + n.toNat % 2 := by
  have := n.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod, show (2 : UInt64).toNat = 2 from rfl]
  omega

theorem fill_two (n : UInt64) (dst : Array α) (value : UInt64 → α) (size : dst.size = n.toNat) :
    (LeanExe.loop (n / 2 + n % 2) dst fun i a =>
      let c := 2 * i
      let r := if c + 1 < n then c + 1 else c
      (a.setIfInBounds c.toNat (value c)).setIfInBounds (c + 1).toNat (value r)) =
      LeanExe.build n value := by
  refine fill (· / 2) size (fun j hj => by rw [pairs]; omega) ?_
  intro i hi a sz
  rw [pairs] at hi
  have bound := n.toNat_lt
  let c := 2 * (UInt64.ofNat i)
  have even : c.toNat = 2 * i := by
    simp only [c, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat]
    omega
  have odd : (c + 1).toNat = 2 * i + 1 := by
    rw [UInt64.toNat_add, even, UInt64.toNat_one]
    omega
  refine ⟨by simpa using sz, fun j hj => ?_⟩
  rw [read_update _ _ _ (by simpa [sz] using hj), read_update _ _ _ (by omega), even, odd]
  by_cases right : 2 * i + 1 = j
  · have lt : c + 1 < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have eq : c + 1 = UInt64.ofNat j := by rw [← right, ← odd, UInt64.ofNat_toNat]
    rw [ite_eq_left right, ite_eq_left lt, eq, ite_eq_left (by omega)]
  rw [ite_eq_right right]
  by_cases left : 2 * i = j
  · have eq : c = UInt64.ofNat j := by rw [← left, ← even, UInt64.ofNat_toNat]
    rw [ite_eq_left left, ite_eq_left (by omega)]
    exact congrArg value eq
  rw [ite_eq_right left, ite_eq_right (by omega)]

#print axioms loop_pair
#print axioms fill_one
#print axioms fill_two

end Performance
