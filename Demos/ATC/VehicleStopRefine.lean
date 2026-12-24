module

public import Demos.ATC.VehicleStopProof
public import Demos.ATC.VehicleStopWords
public import Demos.ATC.ConvoyRefine

@[expose] public section

/-! The word functions against the specification.

* The state of a record is an index below 8 (`index`), whose bits are the record of the previous
  crossing, the bar, and a violation of that record (`index_spec`).
* The state word of evidence is the mask of the indices of the records that it may stand for
  (`possible_spec`), and the two outcome words are the codes of `judged` for the bar and the
  violation (`requirement_possible`, `breach_possible`).
* A word event (`Input`) stands for an event of the history of all participants (`Input.event`),
  and every unrefused tag and pair of runway words is that of an event (`signal_of_tagOk`).  One
  word step on the words of a visit applies the evidence that the event gives about the visit
  (`advance_input`). -/

namespace Demos.ATC.VehicleStop.Words

open Demos.ATC.Convoy (Fact Binding)
open Demos.ATC.VehicleStop

/-! ## The state of a record -/

/-- The effect of an item on the state of a record on runway `r0`, as `effect` gives it for a
tag. -/
def kind (r0 : Runway) : Item → UInt64
  | .fact .stopCall => 1
  | .fresh r => if r = r0 then 2 else 0
  | .fact (.cross r) => if r = r0 then 3 else 0
  | .fact .prior => 4
  | .fact .entered => 5
  | _ => 0

def index (r0 : Runway) (p : Bool) (fs : List Item) : UInt64 :=
  fs.foldl (fun j x => next p (kind r0 x) j) 0

/-- Bit `j` of the word `m`. -/
def has (m j : UInt64) : Bool := (m >>> j) &&& 1 == 1

theorem kind_cases (r0 : Runway) (x : Item) :
    (kind r0 x = 1 ∧ x = .fact .stopCall) ∨ (kind r0 x = 2 ∧ x = .fresh r0) ∨
      (kind r0 x = 3 ∧ x = .fact (.cross r0)) ∨ (kind r0 x = 4 ∧ x = .fact .prior) ∨
      (kind r0 x = 5 ∧ x = .fact .entered) ∨
      (kind r0 x = 0 ∧ x ≠ .fact .stopCall ∧ x ≠ .fresh r0 ∧ x ≠ .fact (.cross r0) ∧
        x ≠ .fact .prior ∧ x ≠ .fact .entered) := by
  cases x with
  | fresh r =>
    by_cases e : r = r0
    · subst e
      simp [kind]
    · simp [kind, e]
  | fact f =>
    cases f with
    | cross r =>
      by_cases e : r = r0
      · subst e
        simp [kind]
      · simp [kind, e]
    | _ => simp [kind]

theorem forall_lt8 {P : UInt64 → Prop}
    (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7) {j : UInt64} (lt : j < 8) : P j := by
  have small : j.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using lt
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : j = j.toNat.toUInt64 := by simp
  rcases (by omega : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨
      j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7) with n | n | n | n | n | n | n | n <;>
    rw [e, n] <;> assumption

/-- The bits of the state after each effect, as one test. -/
def bitsOk (p : Bool) (j : UInt64) : Bool :=
  next p 0 j == j &&
  (next p 1 j < 8 && has (next p 1 j) 0 == has j 0 && has (next p 1 j) 1 == true &&
    has (next p 1 j) 2 == has j 2) &&
  (next p 2 j < 8 && has (next p 2 j) 0 == has j 0 && has (next p 2 j) 1 == false &&
    has (next p 2 j) 2 == has j 2) &&
  (next p 3 j < 8 && has (next p 3 j) 0 == has j 0 &&
    has (next p 3 j) 1 == (has j 1 && p && !has j 0) && has (next p 3 j) 2 == has j 2) &&
  (next p 4 j < 8 && has (next p 4 j) 0 == true && has (next p 4 j) 1 == has j 1 &&
    has (next p 4 j) 2 == has j 2) &&
  (next p 5 j < 8 && has (next p 5 j) 0 == has j 0 && has (next p 5 j) 1 == has j 1 &&
    has (next p 5 j) 2 == (has j 2 || has j 1))

theorem bitsOk_lt8 (p : Bool) {j : UInt64} (lt : j < 8) : bitsOk p j = true := by
  revert lt
  apply forall_lt8
  cases p <;> decide

/-- The bits of the state after each effect. -/
theorem next_bits (p : Bool) {j : UInt64} (lt : j < 8) :
    next p 0 j = j ∧
    (next p 1 j < 8 ∧ has (next p 1 j) 0 = has j 0 ∧ has (next p 1 j) 1 = true ∧
      has (next p 1 j) 2 = has j 2) ∧
    (next p 2 j < 8 ∧ has (next p 2 j) 0 = has j 0 ∧ has (next p 2 j) 1 = false ∧
      has (next p 2 j) 2 = has j 2) ∧
    (next p 3 j < 8 ∧ has (next p 3 j) 0 = has j 0 ∧
      has (next p 3 j) 1 = (has j 1 && p && !has j 0) ∧ has (next p 3 j) 2 = has j 2) ∧
    (next p 4 j < 8 ∧ has (next p 4 j) 0 = true ∧ has (next p 4 j) 1 = has j 1 ∧
      has (next p 4 j) 2 = has j 2) ∧
    (next p 5 j < 8 ∧ has (next p 5 j) 0 = has j 0 ∧ has (next p 5 j) 1 = has j 1 ∧
      has (next p 5 j) 2 = (has j 2 || has j 1)) := by
  have h := bitsOk_lt8 p lt
  simp only [bitsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, ⟨⟨⟨a1, b1⟩, c1⟩, d1⟩⟩, ⟨⟨⟨a2, b2⟩, c2⟩, d2⟩⟩, ⟨⟨⟨a3, b3⟩, c3⟩, d3⟩⟩,
    ⟨⟨⟨a4, b4⟩, c4⟩, d4⟩⟩, ⟨⟨⟨a5, b5⟩, c5⟩, d5⟩⟩ := h
  exact ⟨h0, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩, ⟨a4, b4, c4, d4⟩,
    ⟨a5, b5, c5, d5⟩⟩

theorem index_snoc (r0 : Runway) (p : Bool) (fs : List Item) (x : Item) :
    index r0 p (fs ++ [x]) = next p (kind r0 x) (index r0 p fs) := by
  simp [index, List.foldl_append]

/-- The bits of the state of a record: the previous crossing recorded, the bar, and a
violation. -/
theorem index_spec (r0 : Runway) (p : Bool) (fs : List Item) :
    index r0 p fs < 8 ∧ (has (index r0 p fs) 0 = true ↔ .fact .prior ∈ fs) ∧
      (has (index r0 p fs) 1 = true ↔ Barred r0 p fs) ∧
      (has (index r0 p fs) 2 = true ↔ Violation r0 p fs) := by
  induction fs using Issued.concat_induction with
  | nil =>
    refine ⟨by simp [index], by simp [index, has], ?_, ?_⟩
    · simp only [index, List.foldl_nil]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h not_barred_nil⟩
    · simp only [index, List.foldl_nil]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h not_violation_nil⟩
  | concat fs x ih =>
    obtain ⟨lt, h0, h1, h2⟩ := ih
    obtain ⟨n0, n1, n2, n3, n4, n5⟩ := next_bits p lt
    rw [index_snoc, barred_snoc, violation_snoc, List.mem_append, List.mem_singleton]
    rcases kind_cases r0 x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ |
      ⟨k, a, b, c, d, e⟩
    · rw [k]
      obtain ⟨l, b0, b1, b2⟩ := n1
      exact ⟨l, by simp [b0, h0], by simp [b1], by simp [b2, h2]⟩
    · rw [k]
      obtain ⟨l, b0, b1, b2⟩ := n2
      exact ⟨l, by simp [b0, h0], by simp [b1, Lifts], by simp [b2, h2]⟩
    · rw [k]
      obtain ⟨l, b0, b1, b2⟩ := n3
      refine ⟨l, ?_, ?_, ?_⟩
      · simp [b0, h0]
      · rw [b1]
        cases p <;> simp [Lifts, ← h0, ← h1] <;> cases has (index r0 true fs) 0 <;> simp
      · simp [b2, h2]
    · rw [k]
      obtain ⟨l, b0, b1, b2⟩ := n4
      exact ⟨l, by simp [b0], by simp [b1, h1, Lifts], by simp [b2, h2]⟩
    · rw [k]
      obtain ⟨l, b0, b1, b2⟩ := n5
      exact ⟨l, by simp [b0, h0], by simp [b1, h1, Lifts], by simp [b2, h1, h2, or_comm]⟩
    · rw [k, n0]
      refine ⟨lt, ?_, ?_, ?_⟩
      · simp [h0, Ne.symm d]
      · simp [h1, Lifts, a, b, c]
      · simp [h2, e]

/-! ## The mask of the possible states -/

/-- Some state of the mask `m` reaches state `j` by an item of effect `k`. -/
def reached (p : Bool) (k m j : UInt64) : Bool :=
  (List.range 8).any fun i => has m i.toUInt64 && next p k i.toUInt64 == j

def bitRow (p : Bool) (k m j : UInt64) : Bool :=
  has (image p k m) j == reached p k m j &&
    has (m ||| image p k m) j == (has m j || reached p k m j)

def imageRow (p : Bool) (k m : UInt64) : Bool :=
  image p k m < 256 && (m ||| image p k m) < 256 && (k != 0 || image p k m == m) &&
    (List.range 8).all fun i => bitRow p k m i.toUInt64

/-- The table of the image of every mask below 256: its bits, its range, and the image of the
effect 0. -/
def imageTable : Bool :=
  [0, 1, 2, 3, 4, 5].all fun k => [false, true].all fun p => (List.range 256).all fun n =>
    imageRow p k n.toUInt64

theorem imageTable_eq : imageTable = true := by decide +kernel

theorem toUInt64_toNat_lt {n : Nat} (h : n < 256) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

theorem any8 (f : UInt64 → Bool) :
    ((List.range 8).any fun i => f i.toUInt64) = true ↔ ∃ i < 8, f i = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, lt, h⟩
    refine ⟨i.toUInt64, ?_, h⟩
    rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_lt (by omega : i < 256)]
    simpa using lt
  · rintro ⟨i, lt, h⟩
    exact ⟨i.toNat, by simpa [UInt64.lt_iff_toNat_lt] using lt, by simpa using h⟩

theorem all_lt {n : Nat} {f : UInt64 → Bool} (h : ((List.range n).all fun i => f i.toUInt64) = true)
    {j : UInt64} (lt : j.toNat < n) : f j = true := by
  have := List.all_eq_true.mp h j.toNat (List.mem_range.mpr lt)
  simpa using this

theorem effect_cases {k : UInt64} (hk : k ≤ 5) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  have : k.toNat ≤ 5 := by simpa [UInt64.le_iff_toNat_le] using hk
  have e : k = k.toNat.toUInt64 := by simp
  rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
    k.toNat = 5) with n | n | n | n | n | n <;> rw [e, n] <;> simp

/-- The image of a mask below 256 by an effect up to 5: its bits are the states that the mask's
states reach, with the mask's own states added for an unresolved event, and both stay below
256.  The effect 0 changes no mask. -/
theorem image_bits (p : Bool) {k m : UInt64} (hk : k ≤ 5) (hm : m < 256) :
    image p k m < 256 ∧ (m ||| image p k m) < 256 ∧ (k = 0 → image p k m = m) ∧
      ∀ j < 8,
        (has (image p k m) j = true ↔ ∃ i < 8, has m i = true ∧ next p k i = j) ∧
        (has (m ||| image p k m) j = true ↔
          has m j = true ∨ ∃ i < 8, has m i = true ∧ next p k i = j) := by
  have rowk := List.all_eq_true.mp imageTable_eq k (by
    rcases effect_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have rowp := List.all_eq_true.mp rowk p (by cases p <;> simp)
  have row := all_lt (f := imageRow p k) rowp (j := m) (by simpa [UInt64.lt_iff_toNat_lt] using hm)
  simp only [imageRow, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at row
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, bits⟩ := row
  refine ⟨i1, i2, fun e => (i3.resolve_left (by simp [e])), fun j lt => ?_⟩
  have b := all_lt (f := bitRow p k m) bits (j := j) (by simpa [UInt64.lt_iff_toNat_lt] using lt)
  simp only [bitRow, Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨b1, b2⟩ := b
  rw [b1, b2, Bool.or_eq_true, reached, any8 fun i => has m i && next p k i == j]
  simp

theorem all8 (f : UInt64 → Bool) :
    ((List.range 8).all fun i => f i.toUInt64) = true ↔ ∀ i < 8, f i = true := by
  constructor
  · intro h i lt
    exact all_lt h (by simpa [UInt64.lt_iff_toNat_lt] using lt)
  · intro h
    refine List.all_eq_true.mpr fun i m => h _ ?_
    rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_lt (by simp at m; omega)]
    simpa using m

theorem kind_le (r0 : Runway) (x : Item) : kind r0 x ≤ 5 := by
  rcases kind_cases r0 x with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k] <;>
    decide

/-- One item of evidence on the mask: the image for a known item, and the image added to the
mask for an unclear one. -/
def stepE (r0 : Runway) (p : Bool) (m : UInt64) : Evidence → UInt64
  | .known i => image p (kind r0 i) m
  | .unclear i => m ||| image p (kind r0 i) m

/-- The mask of the evidence `es`. -/
def possible (r0 : Runway) (p : Bool) (es : List Evidence) : UInt64 :=
  es.foldl (stepE r0 p) 1

theorem possible_snoc (r0 : Runway) (p : Bool) (es : List Evidence) (e : Evidence) :
    possible r0 p (es ++ [e]) = stepE r0 p (possible r0 p es) e := by
  simp [possible, List.foldl_append]

/-- The mask of evidence holds exactly the states of the records that the evidence may stand
for. -/
theorem possible_spec (r0 : Runway) (p : Bool) (es : List Evidence) :
    possible r0 p es < 256 ∧ ∀ j < 8,
      (has (possible r0 p es) j = true ↔ ∃ fs ∈ completions es, index r0 p fs = j) := by
  induction es using Issued.concat_induction with
  | nil =>
    refine ⟨by show (1 : UInt64) < 256; decide, fun j lt => ?_⟩
    simp only [possible, List.foldl_nil, completions, List.mem_singleton, exists_eq_left, index]
    revert lt
    apply forall_lt8 (P := fun j => has 1 j = true ↔ (0 : UInt64) = j)
    decide
  | concat es e ih =>
    obtain ⟨lt, bits⟩ := ih
    rw [possible_snoc]
    cases e with
    | known i =>
      obtain ⟨l, -, -, img⟩ := image_bits p (kind_le r0 i) lt
      refine ⟨l, fun j hj => ?_⟩
      simp only [stepE]
      rw [(img j hj).1]
      constructor
      · rintro ⟨i', hi', hm, rfl⟩
        obtain ⟨fs, mf, rfl⟩ := (bits i' hi').mp hm
        exact ⟨fs ++ [i], mem_completions_append.mpr ⟨fs, mf, [i], by simp [completions], rfl⟩,
          index_snoc r0 p fs i⟩
      · rintro ⟨fs', mf', rfl⟩
        obtain ⟨fs, mf, hs, mh, rfl⟩ := mem_completions_append.mp mf'
        simp only [completions, List.map_cons, List.map_nil, List.mem_singleton] at mh
        subst mh
        exact ⟨index r0 p fs, (index_spec r0 p fs).1, (bits _ (index_spec r0 p fs).1).mpr
          ⟨fs, mf, rfl⟩, (index_snoc r0 p fs i).symm⟩
    | unclear i =>
      obtain ⟨-, l, -, img⟩ := image_bits p (kind_le r0 i) lt
      refine ⟨l, fun j hj => ?_⟩
      simp only [stepE]
      rw [(img j hj).2, bits j hj]
      constructor
      · rintro (⟨fs, mf, rfl⟩ | ⟨i', hi', hm, rfl⟩)
        · exact ⟨fs, mem_completions_append.mpr ⟨fs, mf, [], by simp [completions], by simp⟩,
            rfl⟩
        · obtain ⟨fs, mf, rfl⟩ := (bits i' hi').mp hm
          exact ⟨fs ++ [i], mem_completions_append.mpr ⟨fs, mf, [i], by simp [completions], rfl⟩,
            index_snoc r0 p fs i⟩
      · rintro ⟨fs', mf', rfl⟩
        obtain ⟨fs, mf, hs, mh, rfl⟩ := mem_completions_append.mp mf'
        simp only [completions, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at mh
        rcases mh with rfl | rfl
        · exact .inr ⟨index r0 p fs, (index_spec r0 p fs).1, (bits _ (index_spec r0 p fs).1).mpr
            ⟨fs, mf, rfl⟩, (index_snoc r0 p fs i).symm⟩
        · exact .inl ⟨fs, mf, by simp⟩

/-! ## The outcome words -/

def _root_.Demos.ATC.VehicleStop.Outcome.code : Outcome → UInt64
  | .met => 1
  | .failed => 2
  | .unknown => 3

/-- No state of the mask has bit `b`. -/
def noneHave (m b : UInt64) : Bool :=
  (List.range 8).all fun i => !has m i.toUInt64 || !has i.toUInt64 b

/-- Every state of the mask has bit `b`. -/
def allHave (m b : UInt64) : Bool :=
  (List.range 8).all fun i => !has m i.toUInt64 || has i.toUInt64 b

def outcomeRow (m : UInt64) : Bool :=
  requirement m == (if noneHave m 1 then 1 else if allHave m 1 then 2 else 3) &&
    breach m == (if noneHave m 2 then 1 else if allHave m 2 then 2 else 3)

def outcomeTable : Bool := (List.range 256).all fun n => outcomeRow n.toUInt64

theorem outcomeTable_eq : outcomeTable = true := by decide +kernel

theorem outcome_words {m : UInt64} (hm : m < 256) :
    requirement m = (if noneHave m 1 then 1 else if allHave m 1 then 2 else 3) ∧
      breach m = (if noneHave m 2 then 1 else if allHave m 2 then 2 else 3) := by
  have row := all_lt (f := outcomeRow) outcomeTable_eq (j := m)
    (by simpa [UInt64.lt_iff_toNat_lt] using hm)
  simp only [outcomeRow, Bool.and_eq_true, beq_iff_eq] at row
  exact row

/-- The outcome word of a mask for bit `b` of the states, against the outcome of the criterion
that bit `b` of the state of a record decides. -/
theorem outcome_judged (r0 : Runway) (p : Bool) (es : List Evidence) {P : List Item → Prop}
    [DecidablePred P] {b : UInt64}
    (meaning : ∀ fs, has (index r0 p fs) b = true ↔ P fs) :
    (if noneHave (possible r0 p es) b then (1 : UInt64)
      else if allHave (possible r0 p es) b then 2 else 3) = (judged P es).code := by
  obtain ⟨lt, bits⟩ := possible_spec r0 p es
  have none_iff : noneHave (possible r0 p es) b = true ↔ Judged P es .met := by
    rw [noneHave, all8 fun i => !has (possible r0 p es) i || !has i b]
    constructor
    · intro h fs mf pf
      have hi := (index_spec r0 p fs).1
      have := h _ hi
      rw [(bits _ hi).mpr ⟨fs, mf, rfl⟩, (meaning fs).mpr pf] at this
      simp at this
    · intro h j hj
      cases hm : has (possible r0 p es) j
      · rfl
      · obtain ⟨fs, mf, rfl⟩ := (bits j hj).mp hm
        have := h fs mf
        rw [← meaning fs] at this
        simpa using this
  have all_iff : allHave (possible r0 p es) b = true ↔ Judged P es .failed := by
    rw [allHave, all8 fun i => !has (possible r0 p es) i || has i b]
    constructor
    · intro h fs mf
      have hi := (index_spec r0 p fs).1
      have := h _ hi
      rw [(bits _ hi).mpr ⟨fs, mf, rfl⟩] at this
      exact (meaning fs).mp (by simpa using this)
    · intro h j hj
      cases hm : has (possible r0 p es) j
      · rfl
      · obtain ⟨fs, mf, rfl⟩ := (bits j hj).mp hm
        simpa using (meaning fs).mpr (h fs mf)
  by_cases n : noneHave (possible r0 p es) b = true
  · rw [ite_eq_left n, (judged_iff es .met).mp (none_iff.mp n)]
    rfl
  · rw [ite_eq_right n]
    by_cases a : allHave (possible r0 p es) b = true
    · rw [ite_eq_left a, (judged_iff es .failed).mp (all_iff.mp a)]
      rfl
    · rw [ite_eq_right a]
      obtain ⟨v, hv⟩ := judged_exists P es
      cases v
      · exact absurd (none_iff.mpr hv) n
      · exact absurd (all_iff.mpr hv) a
      · rw [(judged_iff es .unknown).mp hv]
        rfl

/-- The outcome words of the mask of evidence are the codes of the post-stop rule for an entry
and for the recorded entries. -/
theorem requirement_possible (r0 : Runway) (p : Bool) (es : List Evidence) :
    requirement (possible r0 p es) = (judged (Barred r0 p) es).code := by
  rw [(outcome_words (possible_spec r0 p es).1).1]
  exact outcome_judged r0 p es fun fs => (index_spec r0 p fs).2.2.1

theorem breach_possible (r0 : Runway) (p : Bool) (es : List Evidence) :
    breach (possible r0 p es) = (judged (Violation r0 p) es).code := by
  rw [(outcome_words (possible_spec r0 p es).1).2]
  exact outcome_judged r0 p es fun fs => (index_spec r0 p fs).2.2.2

/-! ## Word events -/

/-- An item whose runway is a pair of words: a fact of the convoy interface, or a fresh movement
instruction that names the runway `(a, s)`. -/
inductive Signal where
  | convoy (e : Convoy.Words.Event)
  | fresh (a s : UInt64)
  deriving DecidableEq, Repr

def Signal.tag : Signal → UInt64
  | .convoy e => e.tag
  | .fresh .. => 28

def Signal.runway : Signal → UInt64 × UInt64
  | .convoy e => e.runway
  | .fresh a s => (a, s)

def Signal.item : Signal → Item
  | .convoy e => .fact e.fact
  | .fresh a s => .fresh (Convoy.Words.runwayOf a s)

/-- One event at the interface: the participant and visit words, each 0 when missing, and the
item. -/
structure Input where
  participant : UInt64
  visit : UInt64
  signal : Signal
  deriving DecidableEq, Repr

/-- The event of the history that the words stand for. -/
def Input.event (i : Input) : Event UInt64 :=
  ⟨if i.participant = 0 then none else some ⟨i.participant.toNat⟩,
    if i.visit = 0 then none else some i.visit, i.signal.item⟩

theorem tagOk_signal (x : Signal) : tagOk x.tag x.runway.1 x.runway.2 = true := by
  cases x with
  | fresh a s => simp [tagOk, takesRunway, Signal.tag]
  | convoy e => cases e <;> simp [tagOk, takesRunway, Signal.tag, Signal.runway,
      Convoy.Words.Event.tag, Convoy.Words.Event.runway]

/-- Every unrefused tag and pair of runway words is that of an item. -/
theorem signal_of_tagOk {t a s : UInt64} (h : tagOk t a s = true) :
    ∃ x : Signal, x.tag = t ∧ x.runway = (a, s) := by
  by_cases e : t = 28
  · exact ⟨.fresh a s, e.symm, rfl⟩
  · have c : Convoy.Words.tagOk t a s = true := by
      simp only [tagOk, takesRunway, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, e, or_false] at h
      have lt : t ≤ 27 := by
        have : t.toNat ≤ 28 := by simpa [UInt64.le_iff_toNat_le] using h.1.2
        have : t.toNat ≠ 28 := fun n => e (by simpa using congrArg Nat.toUInt64 n)
        simpa [UInt64.le_iff_toNat_le] using (by omega : t.toNat ≤ 27)
      simp only [Convoy.Words.tagOk, Convoy.Words.takesRunway, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨h.1.1, lt⟩, h.2⟩
    obtain ⟨ev, et, er⟩ := Convoy.Words.event_of_tagOk c
    exact ⟨.convoy ev, et, er⟩

/-- The runway that the item of a signal names: the signal's runway words for the tags 1 and
28, and none otherwise. -/
theorem named_signal (x : Signal) :
    x.item.named = if x.tag = 1 ∨ x.tag = 28 then [Convoy.Words.runwayOf x.runway.1 x.runway.2]
      else [] := by
  cases x with
  | fresh a s => simp [Signal.item, Signal.tag, Signal.runway, Item.named]
  | convoy e => cases e <;> simp [Signal.item, Signal.tag, Signal.runway, Item.named,
      Convoy.Words.Event.tag, Convoy.Words.Event.runway, Convoy.Words.Event.fact]

/-- The effect of a signal's item on a record of runway `r0`, when the item names `r0` or none,
and of the item with `r0` for its runway: the effect of its tag. -/
theorem kind_signal (r0 : Runway) (x : Signal) :
    kind r0 (x.item.on r0) = effect x.tag ∧
      ((∀ r ∈ x.item.named, r = r0) → kind r0 x.item = effect x.tag) := by
  cases x with
  | fresh a s =>
    simp only [Signal.item, Signal.tag, Item.on, Item.named, List.mem_singleton, forall_eq]
    exact ⟨by simp [kind, effect], fun e => by simp [kind, effect, e]⟩
  | convoy e =>
    cases e
    case cross a s =>
      simp only [Signal.item, Signal.tag, Item.on, Item.named, Convoy.Words.Event.fact,
        Convoy.Words.Event.tag, List.mem_singleton, forall_eq]
      exact ⟨by simp [kind, effect], fun e => by simp [kind, effect, e]⟩
    all_goals simp [Signal.item, Signal.tag, Item.on, kind, effect, Convoy.Words.Event.fact,
      Convoy.Words.Event.tag]

/-! ## The words of a visit -/

/-- The words of a visit's binding: the participant, the key, the runway's airport and strip,
and 1 when the route has a previous runway. -/
structure Visit where
  participant : UInt64
  key : UInt64
  airport : UInt64
  strip : UInt64
  previous : UInt64
  deriving DecidableEq, Repr

/-- The words that `observe` accepts for a binding. -/
def Visit.valid (v : Visit) : Bool :=
  v.participant != 0 && v.key != 0 && v.airport != 0 && v.strip != 0 && v.previous ≤ 1

/-- The binding has the visit's words. -/
def Visit.Binds (v : Visit) (b : Binding UInt64) : Prop :=
  b.visit.movement.aircraft = ⟨v.participant.toNat⟩ ∧ b.visit.key = v.key ∧
    b.runway = Convoy.Words.runwayOf v.airport v.strip ∧ b.predecessor = (v.previous == 1)

/-- A binding with the visit's words: point 1 of its runway, with instructions from position 1. -/
def Visit.binding (v : Visit) : Binding UInt64 :=
  ⟨⟨v.key, ⟨⟨Convoy.Words.runwayOf v.airport v.strip, ⟨1⟩⟩, ⟨v.participant.toNat⟩, ⟨1⟩⟩⟩,
    v.previous == 1⟩

theorem Visit.binds_binding (v : Visit) : v.Binds v.binding := ⟨rfl, rfl, rfl, rfl⟩

theorem nameMatch_cases (x y : UInt64) :
    (nameMatch x y = 1 ↔ x = y) ∧ (nameMatch x y = 0 ↔ ¬(x = 0 ∨ x = y)) ∧
      (nameMatch x y = 0 ∨ nameMatch x y = 1 ∨ nameMatch x y = 2) := by
  unfold nameMatch
  by_cases e : x = y
  · simp [e]
  · by_cases z : x = 0
    · subst z
      simp [e]
    · simp [e, z]

/-- The participant's bearing, with another participant on the visit's key unresolved. -/
theorem participant_cases (ep vp ek vk : UInt64) :
    ((if nameMatch ek vk == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) = 1 ↔
        ep = vp) ∧
      ((if nameMatch ek vk == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) = 0 ↔
        ¬(ep = 0 ∨ ep = vp ∨ ek = vk)) ∧
      ((if nameMatch ek vk == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) = 0 ∨
        (if nameMatch ek vk == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) = 1 ∨
        (if nameMatch ek vk == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) = 2) := by
  unfold nameMatch
  by_cases e : ep = vp
  · subst e
    simp
  · by_cases z : ep = 0
    · subst z
      by_cases k : ek = vk <;> simp [e, k]
    · by_cases k : ek = vk
      · subst k
        simp [e, z]
      · by_cases kz : ek = 0
        · subst kz
          simp [e, z, k]
        · simp [e, z, k, kz]

theorem both_cases {x y : UInt64} (hx : x = 0 ∨ x = 1 ∨ x = 2) (hy : y = 0 ∨ y = 1 ∨ y = 2) :
    (both x y = 1 ↔ x = 1 ∧ y = 1) ∧ (both x y = 0 ↔ x = 0 ∨ y = 0) ∧
      (both x y = 0 ∨ both x y = 1 ∨ both x y = 2) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

theorem name_eq {x y : UInt64} (hy : y ≠ 0) {α : Type} (f : UInt64 → α)
    (inj : ∀ a b, f a = f b → a = b) :
    ((if x = 0 then none else some (f x)) = some (f y) ↔ x = y) ∧
      ((if x = 0 then none else some (f x)) = none ↔ x = 0) := by
  by_cases z : x = 0
  · subst z
    simp [Ne.symm hy]
  · simp only [z, ↓reduceIte, Option.some.injEq, reduceCtorEq]
    exact ⟨⟨inj _ _, fun h => by rw [h]⟩, trivial⟩

/-- The bearing word of an event on a visit with valid words: 1 when the event concerns the visit,
2 when it may, and 0 otherwise. -/
theorem bearing_eq (v : Visit) (ok : v.valid = true) {b : Binding UInt64} (hb : v.Binds b)
    (i : Input) :
    (bearing v.participant v.key v.airport v.strip i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 = 1 ↔ Concerns b i.event) ∧
      (bearing v.participant v.key v.airport v.strip i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 = 0 ↔ ¬MayConcern b i.event) ∧
      (bearing v.participant v.key v.airport v.strip i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 = 0 ∨
       bearing v.participant v.key v.airport v.strip i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 = 1 ∨
       bearing v.participant v.key v.airport v.strip i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 = 2) := by
  simp only [Visit.valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨np, nk⟩, na⟩, ns⟩, _⟩ := ok
  obtain ⟨bp, bk, br, -⟩ := hb
  have who := name_eq (x := i.participant) np (fun w => (⟨w.toNat⟩ : Aircraft))
    (fun a b h => by simpa using UInt64.toNat_inj.mp (by simpa using h))
  have key := name_eq (x := i.visit) nk id (fun _ _ h => h)
  simp only [id_eq] at key
  have cp := participant_cases i.participant v.participant i.visit v.key
  have ck := nameMatch_cases i.visit v.key
  have ca := nameMatch_cases i.signal.runway.1 v.airport
  have cs := nameMatch_cases i.signal.runway.2 v.strip
  have bw := both_cases cp.2.2 ck.2.2
  have brw := both_cases ca.2.2 cs.2.2
  have mayBe : MayBe b.runway (Convoy.Words.runwayOf i.signal.runway.1 i.signal.runway.2) ↔
      (i.signal.runway.1 = 0 ∨ i.signal.runway.1 = v.airport) ∧
        (i.signal.runway.2 = 0 ∨ i.signal.runway.2 = v.strip) := by
    rw [br]
    simp only [MayBe, Convoy.Words.runwayOf, Id.mk.injEq]
    simp only [← UInt64.toNat_inj, UInt64.toNat_zero]
  have same : Convoy.Words.runwayOf i.signal.runway.1 i.signal.runway.2 = b.runway ↔
      i.signal.runway.1 = v.airport ∧ i.signal.runway.2 = v.strip := by
    rw [br, Convoy.Words.runwayOf_inj]
  simp only [Concerns, MayConcern, Input.event, bp, bk, who.1, who.2, key.1, key.2]
  rw [named_signal]
  unfold bearing
  by_cases t : i.signal.tag = 1 ∨ i.signal.tag = 28
  · have t' : (i.signal.tag == 1 || i.signal.tag == 28) = true := by
      rcases t with t | t <;> simp [t]
    simp only [t, t', ↓reduceIte, List.mem_singleton, forall_eq, same, mayBe]
    have bo := both_cases bw.2.2 brw.2.2
    refine ⟨by rw [bo.1, bw.1, brw.1, cp.1, ck.1, ca.1, cs.1, and_assoc], ?_, bo.2.2⟩
    rw [bo.2.1, bw.2.1, brw.2.1, cp.2.1, ck.2.1, ca.2.1, cs.2.1]
    simp only [Classical.not_and_iff_not_or_not, or_assoc]
  · have t' : (i.signal.tag == 1 || i.signal.tag == 28) = false := by
      simp only [not_or] at t
      simp [t.1, t.2]
    simp only [t, t', ↓reduceIte, Bool.false_eq_true, List.not_mem_nil, false_implies,
      implies_true, and_true]
    refine ⟨by rw [bw.1, cp.1, ck.1], ?_, bw.2.2⟩
    rw [bw.2.1, cp.2.1, ck.2.1]
    simp only [Classical.not_and_iff_not_or_not]

/-- One word step on the words of a visit applies the evidence that the event gives about the
visit. -/
theorem advance_input (v : Visit) (ok : v.valid = true) {b : Binding UInt64} (hb : v.Binds b)
    {m : UInt64} (hm : m < 256) (i : Input) :
    advance (v.previous == 1) v.participant v.key v.airport v.strip m i.signal.tag
        i.participant i.visit i.signal.runway.1 i.signal.runway.2 =
      match i.event.evidence b with
      | none => m
      | some e => stepE b.runway b.predecessor m e := by
  have be := bearing_eq v ok hb i
  have ks := kind_signal b.runway i.signal
  have pb : b.predecessor = (v.previous == 1) := hb.2.2.2
  have ek : effect i.signal.tag ≤ 5 := by
    unfold effect
    repeat' split
    all_goals decide
  obtain ⟨-, -, zero, -⟩ := image_bits (v.previous == 1) (k := 0) (by decide) hm
  unfold advance
  simp only [Event.evidence]
  rcases be.2.2 with w | w | w
  · have nm := be.2.1.mp w
    have nc : ¬Concerns b i.event := fun c => nm (by
      obtain ⟨c1, c2, c3⟩ := c
      exact ⟨.inr (.inl c1), .inr c2, fun r mr => by rw [c3 r mr]; exact ⟨.inr rfl, .inr rfl⟩⟩)
    simp [w, nc, nm]
  · have c := be.1.mp w
    have kc : kind b.runway i.event.item = effect i.signal.tag := ks.2 c.2.2
    simp only [w, c, ↓reduceIte, stepE, pb]
    by_cases z : effect i.signal.tag = 0
    · simp only [z, kc, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      exact (zero rfl).symm
    · simp [z, kc]
  · have nc : ¬Concerns b i.event := fun c => by rw [be.1.mpr c] at w; exact absurd w (by decide)
    have mc : MayConcern b i.event :=
      Classical.byContradiction fun nm => by rw [be.2.1.mpr nm] at w; exact absurd w (by decide)
    have kc : kind b.runway (i.event.item.on b.runway) = effect i.signal.tag := ks.1
    simp only [w, nc, mc, ↓reduceIte, stepE, pb]
    by_cases z : effect i.signal.tag = 0
    · simp only [z, kc, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [zero rfl, UInt64.or_self]
    · simp [z, kc]

/-! ## Calls over a history -/

theorem possible_ne_zero (r0 : Runway) (p : Bool) (es : List Evidence) :
    possible r0 p es ≠ 0 := by
  obtain ⟨fs, mf⟩ := completions_nonempty es
  have h := ((possible_spec r0 p es).2 _ (index_spec r0 p fs).1).mpr ⟨fs, mf, rfl⟩
  intro z
  rw [z] at h
  revert h
  generalize index r0 p fs = j
  simp [has]

theorem possible_append (r0 : Runway) (p : Bool) (es : List Evidence) (e : Option Evidence) :
    possible r0 p (es ++ e.toList) =
      match e with
      | none => possible r0 p es
      | some e => stepE r0 p (possible r0 p es) e := by
  cases e <;> simp [possible, List.foldl_append]

/-- One call on the state word of a history's evidence, with the words of an event, returns the
state word of the history with the event and the codes of the post-stop rule for an entry and for
the recorded entries after it. -/
theorem observe_input (v : Visit) (ok : v.valid = true) {b : Binding UInt64} (hb : v.Binds b)
    (h : List (Event UInt64)) (i : Input) :
    observe v.participant v.key v.airport v.strip v.previous
        (possible b.runway b.predecessor (evidence b h)) i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 =
      (possible b.runway b.predecessor (evidence b (h ++ [i.event])),
        (judged (Barred b.runway b.predecessor) (evidence b (h ++ [i.event]))).code,
        (judged (Violation b.runway b.predecessor) (evidence b (h ++ [i.event]))).code) := by
  have lt := (possible_spec b.runway b.predecessor (evidence b h)).1
  have nz := possible_ne_zero b.runway b.predecessor (evidence b h)
  have tag := tagOk_signal i.signal
  have ok' := ok
  simp only [Visit.valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ok'
  obtain ⟨⟨⟨⟨np, nk⟩, na⟩, ns⟩, pv⟩ := ok'
  have ev : evidence b (h ++ [i.event]) = evidence b h ++ (i.event.evidence b).toList := by
    simp only [evidence, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases i.event.evidence b <;> rfl
  have step : possible b.runway b.predecessor (evidence b (h ++ [i.event])) =
      advance (v.previous == 1) v.participant v.key v.airport v.strip
        (possible b.runway b.predecessor (evidence b h)) i.signal.tag i.participant i.visit
        i.signal.runway.1 i.signal.runway.2 := by
    rw [advance_input v ok hb lt i, ev, possible_append]
  have big : ¬(possible b.runway b.predecessor (evidence b h) > 255) := by
    intro g
    have : (possible b.runway b.predecessor (evidence b h)).toNat < 256 := by
      simpa [UInt64.lt_iff_toNat_lt] using lt
    have : 255 < (possible b.runway b.predecessor (evidence b h)).toNat := by
      simpa [UInt64.lt_iff_toNat_lt] using g
    omega
  have prev : ¬(v.previous > 1) := by
    intro g
    have : v.previous.toNat ≤ 1 := by simpa [UInt64.le_iff_toNat_le] using pv
    have : 1 < v.previous.toNat := by simpa [UInt64.lt_iff_toNat_lt] using g
    omega
  unfold observe
  rw [← step, ite_eq_right (by simp [np, nk, na, ns, nz, big, prev, tag])]
  dsimp only
  rw [requirement_possible, breach_possible]

/-- The state word after the calls for the inputs `is` from the state word 1. -/
def run (v : Visit) (is : List Input) : UInt64 :=
  is.foldl (fun m i => (observe v.participant v.key v.airport v.strip v.previous m i.signal.tag
    i.participant i.visit i.signal.runway.1 i.signal.runway.2).1) 1

/-- The state word after any inputs is the mask of the evidence that their events give about the
visit. -/
theorem run_possible (v : Visit) (ok : v.valid = true) {b : Binding UInt64} (hb : v.Binds b)
    (is : List Input) :
    run v is = possible b.runway b.predecessor (evidence b (is.map Input.event)) := by
  induction is using Issued.concat_induction with
  | nil => rfl
  | concat is i ih =>
    rw [run, List.foldl_append, ← run, ih, List.foldl_cons, List.foldl_nil,
      observe_input v ok hb, List.map_append, List.map_cons, List.map_nil]

end Demos.ATC.VehicleStop.Words
