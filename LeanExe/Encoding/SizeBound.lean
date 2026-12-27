module

public import LeanExe.Encoding.Completeness.Basic

@[expose] public section

namespace Wasm.Encoding

private theorem unsigned_mono (fuel : Nat) {m n : Nat} (h : m ≤ n) :
    (unsignedFuel fuel m).length ≤ (unsignedFuel fuel n).length := by
  induction fuel generalizing m n with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [unsignedFuel]
    split <;> split <;> simp only [List.length_cons, List.length_nil]
    · exact Nat.le_refl _
    · omega
    · omega
    · exact Nat.succ_le_succ (ih (by omega))

theorem Size.u32_mono {m n : Nat} (h : m ≤ n) : Size.u32 m ≤ Size.u32 n :=
  unsigned_mono _ h

private theorem digits_le {w : Nat} {bytes : Spec.Bytes} {n : Nat}
    (h : Spec.Unsigned w bytes n) (fuel : Nat) : (unsignedFuel fuel n).length ≤ bytes.length := by
  induction h generalizing fuel with
  | terminal _ byte _ low _ => cases fuel <;> simp [unsignedFuel, low]
  | next _ byte _ value _ high _ ih =>
    cases fuel with
    | zero => exact Nat.zero_le _
    | succ fuel =>
      rw [unsignedFuel]
      split
      · simp
      · have := byte.toNat_lt
        rw [show (byte.toNat - 128 + 128 * value) / 128 = value by omega]
        exact Nat.succ_le_succ (ih fuel)

theorem Size.u32_le {bytes : Spec.Bytes} {n : Nat} (h : Spec.Unsigned 32 bytes n) :
    Size.u32 n ≤ bytes.length := digits_le h _

private theorem digits_double (fuel m n : Nat) (le : m ≤ 2 * n + 1) :
    (unsignedFuel fuel m).length ≤ (unsignedFuel fuel n).length + 1 := by
  induction fuel generalizing m n with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    simp only [unsignedFuel]
    split
    · simp
    · split
      · have small : m / 128 < 128 := by omega
        cases fuel <;> simp [unsignedFuel, small]
      · exact Nat.succ_le_succ (ih _ _ (by omega))

theorem Size.u32_add (m n : Nat) : Size.u32 (m + n) ≤ Size.u32 m + Size.u32 n := by
  have pos (k : Nat) : 0 < Size.u32 k := by
    change 0 < (unsignedFuel (4 + 1) k).length
    rw [unsignedFuel]
    split <;> simp
  have step (x y : Nat) (h : x ≤ y) : Size.u32 (x + y) ≤ Size.u32 x + Size.u32 y := by
    have hw : Size.u32 (x + y) ≤ Size.u32 y + 1 := digits_double _ _ _ (by omega)
    have := pos x
    omega
  rcases Nat.le_total m n with h | h
  · exact step m n h
  · rw [Nat.add_comm m, Nat.add_comm (Size.u32 m)]
    exact step n m h

/-- Whenever the reference encoder succeeds, the candidate succeeds within its byte count. -/
def NoLarger (candidate : Result r x) (reference : Result s y) : Prop :=
  ∀ old, reference = .ok old →
    ∃ new, candidate = .ok new ∧ new.val.length ≤ old.val.length

namespace NoLarger

theorem ok {a : Encoded r x} {b : Encoded s y} (le : a.val.length ≤ b.val.length) :
    NoLarger (.ok a) (.ok b) := by
  intro old eq
  cases eq
  exact ⟨_, rfl, le⟩

theorem same {α : Type} {input : Except String α} {f : α → Result r x} {g : α → Result s y}
    (step : ∀ a, NoLarger (f a) (g a)) :
    NoLarger (input >>= f : Except String _) (input >>= g : Except String _) := by
  cases input with
  | error msg => intro old eq; contradiction
  | ok a => exact step a

theorem bind {a : Result r x} {b : Result s y} {f : Encoded r x → Result t u}
    {g : Encoded s y → Result v w} (h : NoLarger a b)
    (step : ∀ i j, i.val.length ≤ j.val.length → NoLarger (f i) (g j)) :
    NoLarger (a >>= f : Except String _) (b >>= g : Except String _) := by
  cases hb : b with
  | error msg => intro old eq; contradiction
  | ok j =>
    obtain ⟨i, ha, le⟩ := h j hb
    rw [ha]
    exact step i j le

theorem count {m n : Nat} (h : m ≤ n) : NoLarger (u32 m) (u32 n) := by
  intro old eq
  by_cases bound : n < 2 ^ 32
  · obtain ⟨a, ha, la⟩ := u32_produces m (Nat.lt_of_le_of_lt h bound)
    obtain ⟨b, hb, lb⟩ := u32_produces n bound
    cases Except.ok.inj (hb.symm.trans eq)
    exact ⟨a, ha, by rw [la, lb]; exact Size.u32_mono h⟩
  · simp [u32, bound] at eq

theorem sized {a : Encoded r x} {b : Encoded s y} (le : a.val.length ≤ b.val.length) :
    NoLarger (Encoding.sized a) (Encoding.sized b) := by
  unfold Encoding.sized
  refine bind (count le) fun i j h => ok ?_
  simp only [List.length_append]
  exact Nat.add_le_add h le

theorem sectionBytes (id : UInt8) {a : Encoded r x} {b : Encoded s y}
    (le : a.val.length ≤ b.val.length) :
    NoLarger (Encoding.sectionBytes id a) (Encoding.sectionBytes id b) := by
  unfold Encoding.sectionBytes
  refine bind (count le) fun i j h => ok ?_
  simp only [List.length_cons, List.length_append]
  exact Nat.succ_le_succ (Nat.add_le_add h le)

theorem vector {f : (x : α) → Result r x} {g : (x : α) → Result s x}
    (le : ∀ x, NoLarger (f x) (g x)) (xs : List α) :
    NoLarger (Encoding.vector f xs) (Encoding.vector g xs) := by
  have body : NoLarger (items f xs) (items g xs) := by
    induction xs with
    | nil => exact ok (Nat.le_refl _)
    | cons x xs ih =>
      rw [items, items]
      refine bind (le x) fun _ _ h => bind ih fun _ _ t => ok ?_
      simp only [List.length_append]
      exact Nat.add_le_add h t
  unfold Encoding.vector
  refine same fun c => bind body fun _ _ h => ok ?_
  simp only [List.length_append]
  exact Nat.add_le_add_left h _

end NoLarger

namespace LocalFormat

variable {a b : LocalFormat}

theorem body_size (le : ∀ ts, NoLarger (a.write ts) (b.write ts)) (f : Wasm.Function) :
    NoLarger (a.functionBody f) (b.functionBody f) := by
  unfold functionBody
  refine NoLarger.bind (le f.locals) fun _ _ h =>
    NoLarger.same fun _ => NoLarger.sized ?_
  simp only [List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

theorem module_size (le : ∀ ts, NoLarger (a.write ts) (b.write ts)) (m : Wasm.Module) :
    NoLarger (a.module m) (b.module m) := by
  have codes := NoLarger.vector (body_size le) m.funcs
  have sectionLe : NoLarger (vector a.functionBody m.funcs >>= sectionBytes 10 : Except String _)
      (vector b.functionBody m.funcs >>= sectionBytes 10 : Except String _) :=
    codes.bind fun _ _ h => NoLarger.sectionBytes 10 h
  unfold module
  repeat' refine NoLarger.same fun _ => ?_
  refine sectionLe.bind fun _ _ h => NoLarger.same fun _ => NoLarger.ok ?_
  simp only [List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

theorem encode_size (le : ∀ ts, NoLarger (a.write ts) (b.write ts))
    {m : Wasm.Module} {original : ByteArray} (success : b.encode m = .ok original) :
    ∃ out, a.encode m = .ok out ∧ out.size ≤ original.size := by
  unfold encode at success ⊢
  cases h : b.module m with
  | error msg => simp [h, Except.map] at success
  | ok old =>
    obtain ⟨new, ha, bound⟩ := module_size le m old h
    simp only [h, Except.map, Except.ok.injEq] at success
    subst original
    rw [ha]
    exact ⟨_, rfl, by simpa [ByteArray.size] using bound⟩

end LocalFormat

end Wasm.Encoding
