module

public import Demos.ATC.IssuedProof

@[expose] public section

/-! Words for issued movements.  A state word holds the eight flags of one visit in bits 0
to 7: 1 opened, 2 entered, 4 clear, 8 completed, 16 cancelled, 32 acknowledged, 64 stopped,
and 128 reported.  A tag word names a fact in the order of `Fact`, from 0 for `proposed` to
10 for `stopReport`.  A state word is valid when it is at most 255 and each flag implies the
flag that it extends, which holds exactly for the words that some history reaches. -/

namespace Demos.ATC.Issued

def pack (s : Flags) : UInt64 :=
  (if s.opened then 1 else 0) + (if s.entered then 2 else 0) + (if s.clear then 4 else 0) +
  (if s.completed then 8 else 0) + (if s.cancelled then 16 else 0) +
  (if s.acknowledged then 32 else 0) + (if s.stopped then 64 else 0) +
  (if s.reported then 128 else 0)

def unpack (x : UInt64) : Flags :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
   x &&& 64 != 0, x &&& 128 != 0⟩

/-- `Flags.unresolved` under a name that the compiled module can list beside the word
function `unresolved`. -/
def Flags.due (s : Flags) : Bool := s.opened && !(s.completed || (!s.entered && s.reported))

theorem Flags.due_eq (s : Flags) : s.due = s.unresolved := rfl

/-- Each flag implies the flag that it extends. -/
def Flags.reachable (s : Flags) : Bool :=
  (!s.entered || s.opened) && (!s.completed || s.clear) && (!s.acknowledged || s.cancelled) &&
    (!s.stopped || s.acknowledged) && (!s.reported || s.stopped)

def valid (x : UInt64) : Bool := x ≤ 255 && (unpack x).reachable

/-- Tags in the order of `Fact`.  A tag above 10 reads as `stopReport`, and `observe`
refuses it before reading. -/
def factOf (tag : UInt64) : Fact :=
  if tag = 0 then .proposed
  else if tag = 1 then .withheld
  else if tag = 2 then .withdrawn
  else if tag = 3 then .issued
  else if tag = 4 then .entered
  else if tag = 5 then .clear
  else if tag = 6 then .completionReport
  else if tag = 7 then .cancel
  else if tag = 8 then .acknowledge
  else if tag = 9 then .stopShort
  else .stopReport

/-- The next state word and a code: 0 for an applied fact, 1 for a tag above 10, and 2 for
an invalid state word.  A nonzero code returns the state word as received. -/
def observe (state tag : UInt64) : UInt64 × UInt64 :=
  if valid state then
    if tag ≤ 10 then (pack (next (unpack state) (factOf tag)), 0) else (state, 1)
  else (state, 2)

/-- 1 for an unresolved visit, 0 for a resolved or idle one, and 2 for an invalid word. -/
def unresolved (state : UInt64) : UInt64 :=
  if valid state then (if (unpack state).due then 1 else 0) else 2

/-- 2 for an invalid state word, 1 for an unresolved visit on the runway, and 0 otherwise. -/
def slotCode (airport runway slotAirport slotRunway state : UInt64) : UInt64 :=
  if valid state then
    if slotAirport = airport ∧ slotRunway = runway ∧ (unpack state).due then 1 else 0
  else 2

/-- One step of the strip fold: the larger of the accumulator and the slot's code. -/
def strip (acc airport runway slotAirport slotRunway state : UInt64) : UInt64 :=
  let code := slotCode airport runway slotAirport slotRunway state
  if acc < code then code else acc

/-! Packing. -/

theorem unpack_pack (s : Flags) : unpack (pack s) = s ∧ pack s ≤ 255 := by
  have all : ∀ a b c d e f g h : Bool,
      let t : Flags := ⟨a, b, c, d, e, f, g, h⟩
      unpack (pack t) = t ∧ pack t ≤ 255 := by decide +kernel
  exact all _ _ _ _ _ _ _ _

theorem pack_unpack {x : UInt64} (h : x ≤ 255) : pack (unpack x) = x := by
  have all : ∀ n : Fin 256, pack (unpack (UInt64.ofNat n)) = UInt64.ofNat n := by
    decide +kernel
  have small : x.toNat < 256 := by
    rw [UInt64.le_iff_toNat_le] at h
    exact Nat.lt_succ_of_le h
  simpa using all ⟨x.toNat, small⟩

theorem valid_pack (s : Flags) : valid (pack s) = s.reachable := by
  simp [valid, (unpack_pack s).1, (unpack_pack s).2]

theorem valid_le {x : UInt64} (h : valid x = true) : x ≤ 255 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem valid_reachable {x : UInt64} (h : valid x = true) : (unpack x).reachable = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2

/-! Reachable flags. -/

theorem reachable_next {s : Flags} (r : s.reachable = true) (f : Fact) :
    (next s f).reachable = true := by
  obtain ⟨a, b, c, d, e, g, h, i⟩ := s
  cases f <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;>
    cases h <;> cases i <;> simp_all [next, Flags.reachable]

/-- A history of facts that reaches the flags. -/
def witness (s : Flags) : List Fact :=
  (if s.entered then [.entered] else if s.opened then [.issued] else []) ++
  (if s.completed then [.clear, .completionReport] else if s.clear then [.clear] else []) ++
  (if s.reported then [.cancel, .acknowledge, .stopShort, .stopReport]
   else if s.stopped then [.cancel, .acknowledge, .stopShort]
   else if s.acknowledged then [.cancel, .acknowledge]
   else if s.cancelled then [.cancel] else [])

theorem witness_reaches {s : Flags} (r : s.reachable = true) :
    (witness s).foldl next {} = s := by
  have all : ∀ a b c d e f g h : Bool,
      let t : Flags := ⟨a, b, c, d, e, f, g, h⟩
      t.reachable = true → (witness t).foldl next {} = t := by decide +kernel
  exact all _ _ _ _ _ _ _ _ r

variable {κ : Type} [DecidableEq κ]

theorem replay_facts (v : Visit κ) (fs : List Fact) :
    replay v (fs.map (Event.mk v)) = fs.foldl next {} := by
  induction fs using concat_induction with
  | nil => rfl
  | concat fs f ih => simp [List.map_append, replay_concat, ih]

theorem replay_reachable (v : Visit κ) (h : List (Event κ)) :
    (replay v h).reachable = true := by
  induction h using concat_induction with
  | nil => rfl
  | concat h e ih =>
    rw [replay_concat]
    split
    · exact reachable_next ih _
    · exact ih

/-- The valid words are exactly the packed states of some visit's history. -/
theorem valid_iff (v : Visit κ) (x : UInt64) :
    valid x = true ↔ ∃ h : List (Event κ), x = pack (replay v h) := by
  constructor
  · intro ok
    refine ⟨(witness (unpack x)).map (Event.mk v), ?_⟩
    rw [replay_facts, witness_reaches (valid_reachable ok), pack_unpack (valid_le ok)]
  · rintro ⟨h, rfl⟩
    rw [valid_pack]
    exact replay_reachable v h

/-! Tags. -/

def tagOf (f : Fact) : UInt64 := f.ctorIdx.toUInt64

theorem factOf_tagOf (f : Fact) : factOf (tagOf f) = f := by
  cases f <;> rfl

theorem tagOf_le (f : Fact) : tagOf f ≤ 10 := by
  cases f <;> decide

theorem tagOf_factOf {t : UInt64} (h : t ≤ 10) : tagOf (factOf t) = t := by
  have all : ∀ n : Fin 11, tagOf (factOf (UInt64.ofNat n)) = UInt64.ofNat n := by
    decide +kernel
  have small : t.toNat < 11 := by
    rw [UInt64.le_iff_toNat_le] at h
    exact Nat.lt_succ_of_le h
  simpa using all ⟨t.toNat, small⟩

/-! Raw words. -/

/-- The code of `observe` for every pair of words, and the state word that it returns. -/
theorem observe_spec (state tag : UInt64) :
    ((observe state tag).2 = 2 ↔ valid state = false) ∧
      ((observe state tag).2 = 1 ↔ valid state = true ∧ 10 < tag) ∧
      ((observe state tag).2 = 0 ↔ valid state = true ∧ tag ≤ 10) ∧
      ((observe state tag).2 ≠ 0 → (observe state tag).1 = state) ∧
      ((observe state tag).2 = 0 →
        (observe state tag).1 = pack (next (unpack state) (factOf tag)) ∧
          valid (observe state tag).1 = true) := by
  unfold observe
  by_cases ok : valid state = true
  · by_cases low : tag ≤ 10
    · simp only [ok, low, ↓reduceIte]
      have r := reachable_next (valid_reachable ok) (factOf tag)
      refine ⟨by simp, by simp [UInt64.not_lt.mpr low], by simp, by simp, fun _ => ?_⟩
      simp [valid_pack, r]
    · simp only [ok, low, ↓reduceIte]
      have high : 10 < tag := UInt64.not_le.mp low
      simp [high]
  · simp only [ok, Bool.false_eq_true, ↓reduceIte]
    simp

theorem unresolved_spec (state : UInt64) :
    (unresolved state = 2 ↔ valid state = false) ∧
      (valid state = true →
        (unresolved state = 1 ↔ (unpack state).unresolved = true) ∧
        (unresolved state = 0 ↔ (unpack state).unresolved = false)) := by
  unfold unresolved
  rw [Flags.due_eq]
  by_cases ok : valid state = true
  · simp only [ok, ↓reduceIte, true_implies]
    cases (unpack state).unresolved <;> simp
  · simp [Bool.eq_false_iff.mpr ok]

theorem slotCode_spec (airport runway slotAirport slotRunway state : UInt64) :
    (slotCode airport runway slotAirport slotRunway state = 2 ↔ valid state = false) ∧
      (slotCode airport runway slotAirport slotRunway state = 1 ↔ valid state = true ∧
        slotAirport = airport ∧ slotRunway = runway ∧ (unpack state).unresolved = true) ∧
      (slotCode airport runway slotAirport slotRunway state = 0 ↔ valid state = true ∧
        ¬ (slotAirport = airport ∧ slotRunway = runway ∧ (unpack state).unresolved = true)) := by
  unfold slotCode
  rw [Flags.due_eq]
  by_cases ok : valid state = true
  · simp only [ok, ↓reduceIte, true_and]
    split <;> simp_all
  · simp [Bool.eq_false_iff.mpr ok]

theorem slotCode_le (airport runway slotAirport slotRunway state : UInt64) :
    slotCode airport runway slotAirport slotRunway state ≤ 2 := by
  unfold slotCode
  repeat' split
  all_goals decide

theorem strip_le_iff (acc airport runway slotAirport slotRunway state k : UInt64) :
    strip acc airport runway slotAirport slotRunway state ≤ k ↔
      acc ≤ k ∧ slotCode airport runway slotAirport slotRunway state ≤ k := by
  unfold strip
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  split <;> omega

theorem strip_eq_max (acc airport runway slotAirport slotRunway state : UInt64) :
    strip acc airport runway slotAirport slotRunway state =
      max acc (slotCode airport runway slotAirport slotRunway state) := by
  show (if acc < _ then _ else acc) = (if acc ≤ _ then _ else acc)
  generalize slotCode airport runway slotAirport slotRunway state = code
  by_cases lt : acc < code
  · simp [lt, UInt64.le_of_lt lt]
  · by_cases le : acc ≤ code
    · have : acc = code := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at lt le
        exact UInt64.toNat_inj.mp (by omega)
      simp [this]
    · simp [lt, le]

/-! Idempotence: an immediate repeat of a fact changes nothing. -/

theorem next_next (s : Flags) (f : Fact) : next (next s f) f = next s f := by
  cases f <;> simp [next]

theorem observe_twice {state tag : UInt64} (applied : (observe state tag).2 = 0) :
    observe (observe state tag).1 tag = observe state tag := by
  obtain ⟨ok, low⟩ := (observe_spec state tag).2.2.1.mp applied
  have out := ((observe_spec state tag).2.2.2.2 applied)
  have again : valid (observe state tag).1 = true := out.2
  rw [observe, ite_eq_left again, ite_eq_left low, out.1, (unpack_pack _).1, next_next]
  simp [observe, ok, low]

/-! Agreement with the history. -/

theorem observe_replay (v : Visit κ) (h : List (Event κ)) {tag : UInt64} (low : tag ≤ 10) :
    observe (pack (replay v h)) tag = (pack (replay v (h ++ [⟨v, factOf tag⟩])), 0) := by
  have ok : valid (pack (replay v h)) = true := by
    rw [valid_pack]
    exact replay_reachable v h
  simp [observe, ok, low, (unpack_pack _).1, replay_concat]

theorem unresolved_replay (v : Visit κ) (h : List (Event κ)) :
    unresolved (pack (replay v h)) = if Open h v then 1 else 0 := by
  have ok : valid (pack (replay v h)) = true := by
    rw [valid_pack]
    exact replay_reachable v h
  simp only [unresolved, ok, ↓reduceIte, (unpack_pack _).1, Flags.due_eq]
  by_cases o : Open h v
  · simp [o, unresolved_iff.mpr o]
  · simp [o, mt unresolved_iff.mp o]

end Demos.ATC.Issued
