module

public import Demos.ATC.RescueVerified
public import Demos.ATC.RescueProof
public import Verified.Call

@[expose] public section

/-! Calls of the compiled rescue and firefighting coverage checks, `atcRescue.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `capability` | 13 | conditions, tag, x, y, z | conditions, reply |
| `loss` | 26 | start, last, flags, phase, tag, time, value | start, last, flags, phase, response, restoration, restriction |
| `drill` | 30 | key, alarm, last, flags, tag, vehicle, time | alarm, last, flags, accepted |
| `tally` | 34 | tally alarm, tally last, tally flags, alarm, last, flags | tally alarm, tally last, tally flags |
| `verdict` | 36 | tally alarm, tally last, tally flags, complete | outcome |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: which words each export refuses, that a refused
call returns the state words as received, and that an accepted call returns state words that the
export accepts again and nonzero outcome codes.  `Series` follows real calls over any record:
each call takes the words that the previous call returned, and its outcome words are the codes of
the specification's outcomes for the record so far.

The host keeps one conditions word for the operational record, starting at 0, four words for the
record of each loss, starting at four zeros, and three words for each listed vehicle's view of
the demonstration record, starting at three zeros.  It calls `capability` for each item of the
operational record, `loss` for each event of a loss's record, and `drill` once for each listed
vehicle for each event of the demonstration record, every listed vehicle with its own nonzero key
and every identified vehicle with its own nonzero word.  A query of the demonstration in progress
starts from tally words 0, calls `tally` once for each listed vehicle with the view words that the
vehicle's latest `drill` call returned, and calls `verdict` on the last tally words with the
complete word 1 for a complete roster and 0 otherwise.  The theorems cover the calls and the
specification's outcomes.  The host's evidence, its identities, the completeness of its records
and roster, and the order and times of events, which the documentation of `Demos.ATC.Rescue`
lists, lie outside them. -/

namespace Demos.ATC.Rescue.Words

open Wasm LeanExe.Pipeline Demos.ATC.Rescue

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

/-- Every run of entry `entry` keeps the store and returns the words of a value that meets `P`. -/
def Answers {α : Type} (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (entry : Nat) (args : List UInt64) (words : α → List UInt64) (P : α → Prop) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ out, vs = ((words out).map Value.i64).reverse ∧ P out

theorem answers_of {α : Type} {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit}
    {entry : Nat} {args : List UInt64} {words : α → List UInt64} {out : α} {P : α → Prop}
    (ran : Returned mod env store entry args (words out)) (hp : P out) :
    Answers mod env store entry args words P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

abbrev Two := UInt64 × UInt64
abbrev Three := UInt64 × UInt64 × UInt64
abbrev Four := UInt64 × UInt64 × UInt64 × UInt64
abbrev Seven := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def Two.words (o : Two) : List UInt64 := [o.1, o.2]
def Three.words (o : Three) : List UInt64 := [o.1, o.2.1, o.2.2]
def Four.words (o : Four) : List UInt64 := [o.1, o.2.1, o.2.2.1, o.2.2.2]
def Seven.words (o : Seven) : List UInt64 :=
  [o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2]
def One.words (o : UInt64) : List UInt64 := [o]

theorem capability_call (env : HostEnv Unit) (store : Store Unit) (s tag x y z : UInt64) :
    Returned compiled.module env store 13 [s, tag, x, y, z]
      (Two.words (capability s tag x y z)) := by
  have h := compiled.capability.pure env store (s, tag, x, y, z)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem loss_call (env : HostEnv Unit) (store : Store Unit) (st la fl ph tag t v : UInt64) :
    Returned compiled.module env store 26 [st, la, fl, ph, tag, t, v]
      (Seven.words (loss st la fl ph tag t v)) := by
  have h := compiled.loss.pure env store (st, la, fl, ph, tag, t, v)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem drill_call (env : HostEnv Unit) (store : Store Unit) (k a l f tag v t : UInt64) :
    Returned compiled.module env store 30 [k, a, l, f, tag, v, t]
      (Four.words (drill k a l f tag v t)) := by
  have h := compiled.drill.pure env store (k, a, l, f, tag, v, t)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem tally_call (env : HostEnv Unit) (store : Store Unit) (ta tl tf a l f : UInt64) :
    Returned compiled.module env store 34 [ta, tl, tf, a, l, f]
      (Three.words (tally ta tl tf a l f)) := by
  have h := compiled.tally.pure env store (ta, tl, tf, a, l, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem verdict_call (env : HostEnv Unit) (store : Store Unit) (ta tl tf c : UInt64) :
    Returned compiled.module env store 36 [ta, tl, tf, c] (One.words (verdict ta tl tf c)) := by
  have h := compiled.verdict.pure env store (ta, tl, tf, c)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! ## Arbitrary words -/

/-- The words that `capability` refuses: a conditions word that `fieldsOk` refuses, or an item
outside tags 1 to 4 with evidence at most 2 and zeros, tag 5 with an Index and a group at most 5
and a provided Index at most 6, and tag 6 with words at most 2. -/
def CapRefused (s tag x y z : UInt64) : Prop :=
  fieldsOk s = false ∨ ¬((1 ≤ tag ∧ tag ≤ 4 ∧ x ≤ 2 ∧ y = 0 ∧ z = 0) ∨
    (tag = 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 6) ∨ (tag = 6 ∧ x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2))

theorem ite_ne {c : Prop} [Decidable c] {a b : UInt64} (ha : a ≠ 0) (hb : b ≠ 0) :
    (if c then a else b) ≠ 0 := by
  split
  · exact ha
  · exact hb

theorem readiness_ne (s : UInt64) : readiness s ≠ 0 := by
  unfold readiness
  exact ite_ne (by decide) (ite_ne (by decide) (by decide))

theorem operation_ne (d r l p : UInt64) : operation d r l p ≠ 0 := by
  unfold operation
  exact ite_ne (by decide) (ite_ne (by decide) (by decide))

theorem emergency_ne (a b c : UInt64) : emergency a b c ≠ 0 := by
  unfold emergency
  exact ite_ne (by decide) (ite_ne (by decide) (by decide))

theorem capability_words (s tag x y z : UInt64) :
    (CapRefused s tag x y z → capability s tag x y z = (s, 0)) ∧
      (¬CapRefused s tag x y z → (capability s tag x y z).2 ≠ 0 ∧
        fieldsOk (capability s tag x y z).1 = true ∧
        (5 ≤ tag → (capability s tag x y z).1 = s)) := by
  constructor
  · intro r
    by_cases ok : fieldsOk s = true
    · have r' : ¬((1 ≤ tag ∧ tag ≤ 4 ∧ x ≤ 2 ∧ y = 0 ∧ z = 0) ∨
          (tag = 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 6) ∨ (tag = 6 ∧ x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2)) := by
        rcases r with r | r
        · rw [ok] at r
          exact absurd r (by decide)
        · exact r
      have h1 : ¬((1 ≤ tag && tag ≤ 4 && x ≤ 2 && y == 0 && z == 0) = true) := fun h =>
        r' (.inl (by simpa [and_assoc] using h))
      have h2 : ¬((tag == 5 && x ≤ 5 && y ≤ 5 && z ≤ 6) = true) := fun h =>
        r' (.inr (.inl (by simpa [and_assoc] using h)))
      have h3 : ¬((tag == 6 && x ≤ 2 && y ≤ 2 && z ≤ 2) = true) := fun h =>
        r' (.inr (.inr (by simpa [and_assoc] using h)))
      unfold capability
      simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
    · simp only [Bool.not_eq_true] at ok
      simp [capability, ok]
  · intro r
    have ok : fieldsOk s = true := by
      cases h : fieldsOk s
      · exact absurd (.inl h) r
      · rfl
    have r : (1 ≤ tag ∧ tag ≤ 4 ∧ x ≤ 2 ∧ y = 0 ∧ z = 0) ∨
        (tag = 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 6) ∨ (tag = 6 ∧ x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2) :=
      Classical.byContradiction fun h => r (.inr h)
    unfold capability
    simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases r with ⟨t1, t4, hx, hy, hz⟩ | ⟨t5, hx, hy, hz⟩ | ⟨t6, hx, hy, hz⟩
    · have c : (1 ≤ tag && tag ≤ 4 && x ≤ 2 && y == 0 && z == 0) = true := by
        simp [t1, t4, hx, hy, hz]
      rw [ite_eq_left c]
      have hi : tag - 1 < 4 := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at t1 t4 ⊢
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr t1)]
        simp at t1 t4 ⊢
        omega
      refine ⟨readiness_ne _, (field_set ok hi hx).1, fun h5 => ?_⟩
      simp only [UInt64.le_iff_toNat_le] at h5 t4
      simp at h5 t4
      omega
    · subst t5
      simp [hx, hy, hz, operation_ne, ok]
    · subst t6
      simp [hx, hy, hz, emergency_ne, ok]

/-- The words that `loss` refuses: state words that `lossOk` refuses, a tag outside 1 to 10, and a
value word that the tag does not take. -/
def LossRefused (fl ph tag v : UInt64) : Prop :=
  lossOk fl ph = false ∨ tag = 0 ∨ tag > 10 ∨ (tag = 6 ∧ v > 1) ∨ (tag = 9 ∧ v > 2) ∨
    (tag ≠ 6 ∧ tag ≠ 9 ∧ v ≠ 0)

theorem and3_le (x : UInt64) : x &&& 3 ≤ 3 := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_and]
  exact Nat.and_le_right

theorem fits_unpack {st la fl ph : UInt64} (ok : lossOk fl ph = true) :
    Fits (unpackLoss st la fl ph) := by
  simp only [lossOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨and3_le _, ok.1.2, ok.2⟩

theorem findings_ne (n : Loss) :
    (lossFindings n).1 ≠ 0 ∧ (lossFindings n).2.1 ≠ 0 ∧ (lossFindings n).2.2 ≠ 0 := by
  unfold lossFindings
  by_cases c : n.conflict = true
  · simp [c]
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ite_ne (by decide) (ite_ne (by decide) (ite_ne (by decide) (by decide)))⟩
    · refine ite_ne (by decide) ?_
      split
      · decide
      · rename_i h0
        exact ite_ne (by decide) (by simpa using h0)
    · split
      · decide
      · rename_i h0
        simpa using h0

theorem loss_words_arbitrary (st la fl ph tag t v : UInt64) :
    (LossRefused fl ph tag v → loss st la fl ph tag t v = (st, la, fl, ph, 0, 0, 0)) ∧
      (¬LossRefused fl ph tag v →
        loss st la fl ph tag t v =
          ((lossStep (unpackLoss st la fl ph) tag t v).start,
            (lossStep (unpackLoss st la fl ph) tag t v).last,
            packFlags (lossStep (unpackLoss st la fl ph) tag t v),
            packPhase (lossStep (unpackLoss st la fl ph) tag t v),
            lossFindings (lossStep (unpackLoss st la fl ph) tag t v)) ∧
        lossOk (packFlags (lossStep (unpackLoss st la fl ph) tag t v))
          (packPhase (lossStep (unpackLoss st la fl ph) tag t v)) = true ∧
        (lossFindings (lossStep (unpackLoss st la fl ph) tag t v)).1 ≠ 0 ∧
        (lossFindings (lossStep (unpackLoss st la fl ph) tag t v)).2.1 ≠ 0 ∧
        (lossFindings (lossStep (unpackLoss st la fl ph) tag t v)).2.2 ≠ 0) := by
  constructor
  · intro r
    unfold loss
    rw [ite_eq_left]
    simp only [LossRefused] at r
    rcases r with r | r | r | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2, r3⟩
    · simp [r]
    · simp [r]
    · simp [r]
    · simp [r1, r2]
    · simp [r1, r2]
    · simp [r1, r2, r3]
  · intro r
    simp only [LossRefused, not_or, Bool.not_eq_false, not_and, not_not] at r
    obtain ⟨ok, r0, r10, r6, r9, rv⟩ := r
    have c : (!lossOk fl ph || tag == 0 || tag > 10 || (tag == 6 && v > 1) ||
        (tag == 9 && v > 2) || (tag != 6 && tag != 9 && v != 0)) = false := by
      simp only [ok, r0, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne, ne_eq,
        not_false_eq_true, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        bne_eq_false_iff_eq]
      refine ⟨⟨⟨⟨by simp, by simpa using r10⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases e : tag = 6
        · exact .inr (by simpa using r6 e)
        · exact .inl e
      · by_cases e : tag = 9
        · exact .inr (by simpa using r9 e)
        · exact .inl e
      · by_cases e6 : tag = 6
        · exact .inl (.inl e6)
        · by_cases e9 : tag = 9
          · exact .inl (.inr e9)
          · exact .inr (rv e6 e9)
    have f := fits_step (fits_unpack (st := st) (la := la) ok) tag t v
    have u := (unpack_pack f).2
    unfold loss
    rw [ite_eq_right (by rw [c]; decide)]
    exact ⟨rfl, u, findings_ne _⟩

/-- The words that `drill` refuses: a key 0, a flags word above 1023, a tag outside 1 to 4, and a
nonzero vehicle word with an alarm or a clock observation. -/
def DrillRefused (k f tag v : UInt64) : Prop :=
  k = 0 ∨ f ≥ 1024 ∨ tag = 0 ∨ tag > 4 ∨ ((tag = 1 ∨ tag = 4) ∧ v ≠ 0)

theorem drill_words_arbitrary (k a l f tag v t : UInt64) :
    (DrillRefused k f tag v → drill k a l f tag v t = (a, l, f, 0)) ∧
      (¬DrillRefused k f tag v →
        drill k a l f tag v t =
          ((drillStep k (unpackWatch a l f) tag v t).alarm,
            (drillStep k (unpackWatch a l f) tag v t).last,
            packWatch (drillStep k (unpackWatch a l f) tag v t), 1) ∧
        packWatch (drillStep k (unpackWatch a l f) tag v t) < 1024) := by
  unfold drill DrillRefused
  constructor
  · rintro (r | r | r | r | ⟨r | r, rv⟩) <;> simp [r]
    · simp [rv]
    · simp [rv]
  · intro r
    simp only [not_or, not_and] at r
    obtain ⟨rk, rf, r0, r4, rv⟩ := r
    have c : (k == 0 || decide (f ≥ 1024) || tag == 0 || decide (tag > 4) ||
        ((tag == 1 || tag == 4) && v != 0)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      refine ⟨⟨⟨⟨rk, rf⟩, r0⟩, r4⟩, ?_⟩
      by_cases e : tag = 1 ∨ tag = 4
      · exact .inr (Classical.byContradiction fun h => rv e h)
      · simp only [not_or] at e
        exact .inl ⟨e.1, e.2⟩
    rw [ite_eq_right (by rw [c]; decide)]
    exact ⟨rfl, (unpack_packWatch _).2⟩

theorem tally_words_arbitrary (ta tl tf a l f : UInt64) :
    (tf ≥ 512 → tally ta tl tf a l f = (ta, tl, tf)) ∧
      (¬tf ≥ 512 → (tally ta tl tf a l f).2.2 < 512 ∧
        (f ≥ 1024 → unpackTally (tally ta tl tf a l f).1 (tally ta tl tf a l f).2.1
            (tally ta tl tf a l f).2.2 =
          { unpackTally ta tl tf with some := true, conflict := true }) ∧
        (¬f ≥ 1024 → unpackTally (tally ta tl tf a l f).1 (tally ta tl tf a l f).2.1
            (tally ta tl tf a l f).2.2 =
          tallyStep (unpackTally ta tl tf) (unpackWatch a l f))) := by
  unfold tally
  constructor
  · intro h
    simp [h]
  · intro h
    by_cases hf : f ≥ 1024
    · simp only [h, hf, ↓reduceIte]
      have u := unpack_packTally { unpackTally ta tl tf with some := true, conflict := true }
      exact ⟨u.2, fun _ => u.1, fun n => absurd trivial n⟩
    · simp only [h, hf, ↓reduceIte]
      have u := unpack_packTally (tallyStep (unpackTally ta tl tf) (unpackWatch a l f))
      exact ⟨u.2, fun n => n.elim, fun _ => u.1⟩

theorem verdictOf_ne (T : Tally) (c : Bool) : verdictOf T c ≠ 0 := by
  unfold verdictOf
  repeat' split
  all_goals decide

theorem verdict_words_arbitrary (ta tl tf c : UInt64) :
    (verdict ta tl tf c = 0 ↔ tf ≥ 512 ∨ c > 1) ∧
      (¬(tf ≥ 512 ∨ c > 1) → verdict ta tl tf c = verdictOf (unpackTally ta tl tf) (c == 1)) := by
  by_cases r : tf ≥ 512 ∨ c > 1
  · have e : verdict ta tl tf c = 0 := by
      unfold verdict
      rw [ite_eq_left (by simpa using r)]
    exact ⟨iff_of_true e r, fun n => absurd r n⟩
  · have e : verdict ta tl tf c = verdictOf (unpackTally ta tl tf) (c == 1) := by
      unfold verdict
      rw [ite_eq_right (by simpa using r)]
    exact ⟨iff_of_false (e ▸ verdictOf_ne _ _) r, fun _ => e⟩

/-- Arbitrary words: each export's refused words, that a refused call returns the state words as
received with outcome words 0, and that an accepted call returns state words that the export
accepts again and nonzero outcome words. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ s tag x y z, Answers mod env store 13 [s, tag, x, y, z] Two.words fun out =>
      (out.2 = 0 ↔ CapRefused s tag x y z) ∧ (CapRefused s tag x y z → out.1 = s) ∧
        (¬CapRefused s tag x y z → fieldsOk out.1 = true ∧ (5 ≤ tag → out.1 = s))) ∧
    (∀ st la fl ph tag t v, Answers mod env store 26 [st, la, fl, ph, tag, t, v] Seven.words
      fun out =>
        (LossRefused fl ph tag v → out = (st, la, fl, ph, 0, 0, 0)) ∧
        (¬LossRefused fl ph tag v →
          out = ((lossStep (unpackLoss st la fl ph) tag t v).start,
            (lossStep (unpackLoss st la fl ph) tag t v).last,
            packFlags (lossStep (unpackLoss st la fl ph) tag t v),
            packPhase (lossStep (unpackLoss st la fl ph) tag t v),
            lossFindings (lossStep (unpackLoss st la fl ph) tag t v)) ∧
          lossOk out.2.2.1 out.2.2.2.1 = true ∧ out.2.2.2.2.1 ≠ 0 ∧ out.2.2.2.2.2.1 ≠ 0 ∧
          out.2.2.2.2.2.2 ≠ 0)) ∧
    (∀ k a l f tag v t, Answers mod env store 30 [k, a, l, f, tag, v, t] Four.words fun out =>
      (out.2.2.2 = 0 ↔ DrillRefused k f tag v) ∧
        (DrillRefused k f tag v → out = (a, l, f, 0)) ∧
        (¬DrillRefused k f tag v →
          out = ((drillStep k (unpackWatch a l f) tag v t).alarm,
            (drillStep k (unpackWatch a l f) tag v t).last,
            packWatch (drillStep k (unpackWatch a l f) tag v t), 1) ∧ out.2.2.1 < 1024)) ∧
    (∀ ta tl tf a l f, Answers mod env store 34 [ta, tl, tf, a, l, f] Three.words fun out =>
      (tf ≥ 512 → out = (ta, tl, tf)) ∧
        (¬tf ≥ 512 → out.2.2 < 512 ∧
          (f ≥ 1024 → unpackTally out.1 out.2.1 out.2.2 =
            { unpackTally ta tl tf with some := true, conflict := true }) ∧
          (¬f ≥ 1024 → unpackTally out.1 out.2.1 out.2.2 =
            tallyStep (unpackTally ta tl tf) (unpackWatch a l f)))) ∧
    (∀ ta tl tf c, Answers mod env store 36 [ta, tl, tf, c] One.words fun out =>
      (out = 0 ↔ tf ≥ 512 ∨ c > 1) ∧
        (¬(tf ≥ 512 ∨ c > 1) → out = verdictOf (unpackTally ta tl tf) (c == 1)))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun s tag x y z => answers_of (capability_call env store s tag x y z) ?_,
    fun st la fl ph tag t v => answers_of (loss_call env store st la fl ph tag t v) ?_,
    fun k a l f tag v t => answers_of (drill_call env store k a l f tag v t) ?_,
    fun ta tl tf a l f => answers_of (tally_call env store ta tl tf a l f) ?_,
    fun ta tl tf c => answers_of (verdict_call env store ta tl tf c) ?_⟩
  · have w := capability_words s tag x y z
    by_cases r : CapRefused s tag x y z
    · rw [w.1 r]
      exact ⟨iff_of_true rfl r, fun _ => rfl, fun n => absurd r n⟩
    · obtain ⟨ne, ok, keep⟩ := w.2 r
      exact ⟨iff_of_false ne r, fun n => absurd n r, fun _ => ⟨ok, keep⟩⟩
  · have w := loss_words_arbitrary st la fl ph tag t v
    by_cases r : LossRefused fl ph tag v
    · exact ⟨fun _ => w.1 r, fun n => absurd r n⟩
    · obtain ⟨e, ok, n1, n2, n3⟩ := w.2 r
      rw [e]
      exact ⟨fun n => absurd n r, fun _ => ⟨rfl, ok, n1, n2, n3⟩⟩
  · have w := drill_words_arbitrary k a l f tag v t
    by_cases r : DrillRefused k f tag v
    · rw [w.1 r]
      exact ⟨iff_of_true rfl r, fun _ => rfl, fun n => absurd r n⟩
    · obtain ⟨e, lt⟩ := w.2 r
      rw [e]
      exact ⟨iff_of_false (by simp) r, fun n => absurd n r, fun _ => ⟨rfl, lt⟩⟩
  · exact tally_words_arbitrary ta tl tf a l f
  · exact verdict_words_arbitrary ta tl tf c

/-! ## Calls over records -/

theorem conditionsRun_snoc (pre : List Change) (x : Change) :
    conditionsRun (pre ++ [x]) =
      (capability (conditionsRun pre) x.words.1 x.words.2.1 x.words.2.2.1 x.words.2.2.2).1 := by
  simp [conditionsRun, List.foldl_append]

theorem lossWords_snoc (pre : List (Lapse × UInt64)) (x : Lapse × UInt64) :
    lossWords (pre ++ [x]) = loss (lossWords pre).1 (lossWords pre).2.1 (lossWords pre).2.2.1
      (lossWords pre).2.2.2.1 x.1.tag x.2 x.1.value := by
  simp [lossWords, List.foldl_append]

theorem drillWords_snoc (k : UInt64) (pre : List (Drill UInt64 × UInt64))
    (x : Drill UInt64 × UInt64) :
    drillWords k (pre ++ [x]) =
      ((drill k (drillWords k pre).1 (drillWords k pre).2.1 (drillWords k pre).2.2 x.1.tag
          x.1.value x.2).1,
        (drill k (drillWords k pre).1 (drillWords k pre).2.1 (drillWords k pre).2.2 x.1.tag
          x.1.value x.2).2.1,
        (drill k (drillWords k pre).1 (drillWords k pre).2.1 (drillWords k pre).2.2 x.1.tag
          x.1.value x.2).2.2.1) := by
  simp [drillWords, List.foldl_append]

theorem tallyWords_snoc (pre : List UInt64) (k : UInt64) (rs : List (Drill UInt64 × UInt64)) :
    tallyWords (pre ++ [k]) rs = tally (tallyWords pre rs).1 (tallyWords pre rs).2.1
      (tallyWords pre rs).2.2 (drillWords k rs).1 (drillWords k rs).2.1 (drillWords k rs).2.2 := by
  simp [tallyWords, List.foldl_append]

/-- The reply to an item of the operational record. -/
def Reply (pre : List Change) (x : Change) (o : Outcome) : Prop :=
  match x with
  | .condition _ _ => Ready (pre ++ [x]) o
  | .operation r l p => Operation r l p (ready pre) o
  | .emergency a b c => Emergency a b c o

/-- Calls over records.  On the conditions word of any earlier items, from 0, the call for a valid
item returns the conditions word of all of them and the code of the item's outcome.  On the loss
words of any earlier events of a loss, from four zeros, the call for an event returns the words of
all of them, whose outcome words are the codes of `Response`, `Restoration`, and `Restriction` of
the record so far.  On a listed vehicle's view words of any earlier events, from three zeros, the
call for an event with a valid vehicle returns the view words of all of them.  On the tally words
of the views of a roster's first vehicles, from three zeros, the call with the next vehicle's view
words returns the tally words of the roster with it.  On the tally words of a roster whose keys are
nonzero, after a record of valid events, the verdict word is the code of `Demo`. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (pre : List Change) (x : Change), x.Valid →
      Answers mod env store 13
        [conditionsRun pre, x.words.1, x.words.2.1, x.words.2.2.1, x.words.2.2.2] Two.words
        fun out => out.1 = conditionsRun (pre ++ [x]) ∧ ∀ o, out.2 = o.code ↔ Reply pre x o) ∧
    (∀ (pre : List (Lapse × UInt64)) (x : Lapse × UInt64),
      Answers mod env store 26
        [(lossWords pre).1, (lossWords pre).2.1, (lossWords pre).2.2.1, (lossWords pre).2.2.2.1,
          x.1.tag, x.2, x.1.value] Seven.words
        fun out => out = lossWords (pre ++ [x]) ∧ ∀ o,
          (out.2.2.2.2.1 = o.code ↔ Response (pre ++ [x]) o) ∧
          (out.2.2.2.2.2.1 = o.code ↔ Restoration (pre ++ [x]) o) ∧
          (out.2.2.2.2.2.2 = o.code ↔ Restriction (pre ++ [x]) o)) ∧
    (∀ (k : UInt64), k ≠ 0 → ∀ (pre : List (Drill UInt64 × UInt64)) (x : Drill UInt64 × UInt64),
      x.1.Valid →
      Answers mod env store 30
        [k, (drillWords k pre).1, (drillWords k pre).2.1, (drillWords k pre).2.2, x.1.tag,
          x.1.value, x.2] Four.words
        fun out => (out.1, out.2.1, out.2.2.1) = drillWords k (pre ++ [x]) ∧ out.2.2.2 = 1) ∧
    (∀ (rs : List (Drill UInt64 × UInt64)) (pre : List UInt64) (k : UInt64),
      Answers mod env store 34
        [(tallyWords pre rs).1, (tallyWords pre rs).2.1, (tallyWords pre rs).2.2,
          (drillWords k rs).1, (drillWords k rs).2.1, (drillWords k rs).2.2] Three.words
        fun out => out = tallyWords (pre ++ [k]) rs) ∧
    (∀ (rs : List (Drill UInt64 × UInt64)), (∀ x ∈ rs, x.1.Valid) →
      ∀ (roster : List UInt64), (∀ k ∈ roster, k ≠ 0) → ∀ (complete : Bool),
      Answers mod env store 36
        [(tallyWords roster rs).1, (tallyWords roster rs).2.1, (tallyWords roster rs).2.2,
          if complete then 1 else 0] One.words
        fun out => ∀ o, out = o.code ↔ Demo rs roster complete o)

theorem series : Series compiled.module := by
  intro env store
  refine ⟨fun pre x valid => answers_of (capability_call env store _ _ _ _ _) ?_,
    fun pre x => answers_of (loss_call env store _ _ _ _ _ _ _) ?_,
    fun k nk pre x valid => answers_of (drill_call env store _ _ _ _ _ _ _) ?_,
    fun rs pre k => answers_of (tally_call env store _ _ _ _ _ _) ?_,
    fun rs valid roster keys complete => answers_of (verdict_call env store _ _ _ _) ?_⟩
  · refine ⟨(conditionsRun_snoc pre x).symm, fun o => ?_⟩
    cases x <;> exact capability_reply pre _ valid o
  · refine ⟨(lossWords_snoc pre x).symm, fun o => ?_⟩
    rw [← lossWords_snoc]
    exact loss_words_findings (pre ++ [x]) o
  · refine ⟨(drillWords_snoc k pre x).symm, ?_⟩
    rw [drill_words nk pre, drill_step_words nk]
  · exact (tallyWords_snoc pre k rs).symm
  · exact fun o => verdict_words rs valid roster keys complete o

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "capability", 13), (0, "loss", 26), (0, "drill", 30),
    (0, "tally", 34), (0, "verdict", 36), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "capability" = some 13 ∧ mod.findExport "loss" = some 26 ∧
    mod.findExport "drill" = some 30 ∧ mod.findExport "tally" = some 34 ∧
    mod.findExport "verdict" = some 36 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 7 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[30]? =
      some ⟨List.replicate 7 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[34]? =
      some ⟨List.replicate 6 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[36]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store s tag x y z, Returned mod env store 13 [s, tag, x, y, z]
      (Two.words (capability s tag x y z))) ∧
    (∀ env store st la fl ph tag t v, Returned mod env store 26 [st, la, fl, ph, tag, t, v]
      (Seven.words (loss st la fl ph tag t v))) ∧
    (∀ env store k a l f tag v t, Returned mod env store 30 [k, a, l, f, tag, v, t]
      (Four.words (drill k a l f tag v t))) ∧
    (∀ env store ta tl tf a l f, Returned mod env store 34 [ta, tl, tf, a, l, f]
      (Three.words (tally ta tl tf a l f))) ∧
    (∀ env store ta tl tf c, Returned mod env store 36 [ta, tl, tf, c]
      (One.words (verdict ta tl tf c)))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, capability_call, loss_call, drill_call,
    tally_call, verdict_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms capability_call
#print axioms loss_call
#print axioms drill_call
#print axioms tally_call
#print axioms verdict_call
#print axioms behavior
#print axioms series
#print axioms interface

end Demos.ATC.Rescue.Words
