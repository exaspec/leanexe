module

public import Demos.ATC.LedgerWords
public import Demos.ATC.LedgerProof

@[expose] public section

/-! The word functions against the typed ledger.  On valid words each export computes the typed
function on the values that the words encode (`observe_word`, `gather_word`, `tally_word`,
`propose_word`, `reconcile_word`), and every valid word encodes a value (`slot_of_ok`,
`owner_of_ok`, `acc_of_le`, `code_of_ok`, `tag_of_ok`). -/

namespace Demos.ATC.Ledger

def Result.code : Result → UInt64
  | .met => 1 | .failed => 2 | .pending => 3 | .unknown => 4 | .inconsistent => 5

def Observation.tag : Observation → UInt64
  | .issued => 1 | .entered => 2 | .occupied => 3 | .clear => 4 | .stopShort => 5 | .cancel => 6
  | .report => 7 | .transmission => 8 | .emergency => 9 | .handoff => 10

def Reply.code : Reply → UInt64
  | .recorded => 1 | .granted => 2 | .reconciled => 3 | .reused => 4 | .incomplete => 5
  | .held => 6 | .outstanding => 7 | .unmatched => 8 | .unendorsed w => 10 + w.code

def Slot.word (s : Slot) : UInt64 := (if s.opened then 1 else 0) + (if s.used then 2 else 0)

/-- Every opening uses the visit. -/
def Slot.Reach (s : Slot) : Prop := s.opened = true → s.used = true

end Demos.ATC.Ledger

namespace Demos.ATC.Ledger.Words

open Demos.ATC.Ledger

def ownerWords : Option UInt64 → UInt64 × UInt64
  | none => (0, 0)
  | some k => (1, k)

def accWord : Option Result → UInt64
  | none => 0
  | some c => c.code

def bit (b : Bool) : UInt64 := if b then 1 else 0

/-! ## Valid words -/

theorem small {x : UInt64} {n : Nat} (h : x ≤ UInt64.ofNat n) (hn : n < 2 ^ 64) : x.toNat ≤ n := by
  rw [UInt64.le_iff_toNat_le] at h
  simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hn] using h

theorem acc_cases {a : UInt64} (h : ¬ a > 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  have le : a.toNat ≤ 5 := small (UInt64.not_lt.mp h) (by decide)
  have all : ∀ n : Fin 6, let w := UInt64.ofNat n
      w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by decide
  simpa using all ⟨a.toNat, by omega⟩

theorem tag_cases {t : UInt64} (lo : t ≠ 0) (hi : ¬ t > 10) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by
  have le : t.toNat ≤ 10 := small (UInt64.not_lt.mp hi) (by decide)
  have all : ∀ n : Fin 11, 1 ≤ n.val → let w := UInt64.ofNat n
      w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by
    decide
  have pos : 1 ≤ t.toNat := by
    rcases Nat.eq_zero_or_pos t.toNat with z | p
    · exact absurd (UInt64.toNat_inj.mp (by simpa using z)) lo
    · exact p
  simpa using all ⟨t.toNat, by omega⟩ pos

/-- A valid flag word encodes a reachable slot. -/
theorem slot_of_ok {w : UInt64} (h : slotOk w = true) : ∃ s : Slot, s.Reach ∧ s.word = w := by
  simp only [slotOk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨⟨false, false⟩, by simp [Slot.Reach], rfl⟩
  · exact ⟨⟨false, true⟩, by simp [Slot.Reach], rfl⟩
  · exact ⟨⟨true, true⟩, by simp [Slot.Reach], rfl⟩

theorem slot_ok {s : Slot} (r : s.Reach) : slotOk s.word = true := by
  obtain ⟨o, u⟩ := s
  cases o <;> cases u <;> simp_all [Slot.Reach, Slot.word, slotOk]

/-- Valid owner words encode a free runway or a holder. -/
theorem owner_of_ok {h k : UInt64} (ok : ownerOk h k = true) : ∃ o, ownerWords o = (h, k) := by
  simp only [ownerOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
  rcases ok with rfl | ⟨rfl, rfl⟩
  · exact ⟨some k, rfl⟩
  · exact ⟨none, rfl⟩

theorem owner_ok (o : Option UInt64) : ownerOk (ownerWords o).1 (ownerWords o).2 = true := by
  cases o <;> rfl

theorem acc_of_le {a : UInt64} (h : ¬ a > 5) : ∃ x, accWord x = a := by
  rcases acc_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨none, rfl⟩
  · exact ⟨some .met, rfl⟩
  · exact ⟨some .failed, rfl⟩
  · exact ⟨some .pending, rfl⟩
  · exact ⟨some .unknown, rfl⟩
  · exact ⟨some .inconsistent, rfl⟩

theorem acc_le (x : Option Result) : ¬ accWord x > 5 := by
  rcases x with _ | c
  · decide
  · cases c <;> decide

theorem code_of_ok {c : UInt64} (h : codeOk c = true) : ∃ r : Result, r.code = c := by
  have lo : c ≠ 0 := by
    intro e
    subst e
    simp [codeOk] at h
  have hi : ¬ c > 5 := by
    intro g
    simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h.2 (UInt64.not_le.mpr g)
  rcases acc_cases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl lo
  · exact ⟨.met, rfl⟩
  · exact ⟨.failed, rfl⟩
  · exact ⟨.pending, rfl⟩
  · exact ⟨.unknown, rfl⟩
  · exact ⟨.inconsistent, rfl⟩

theorem tag_of_ok {t : UInt64} (lo : t ≠ 0) (hi : ¬ t > 10) : ∃ o : Observation, o.tag = t := by
  rcases tag_cases lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.issued, rfl⟩
  · exact ⟨.entered, rfl⟩
  · exact ⟨.occupied, rfl⟩
  · exact ⟨.clear, rfl⟩
  · exact ⟨.stopShort, rfl⟩
  · exact ⟨.cancel, rfl⟩
  · exact ⟨.report, rfl⟩
  · exact ⟨.transmission, rfl⟩
  · exact ⟨.emergency, rfl⟩
  · exact ⟨.handoff, rfl⟩

/-- The reply that a code names. -/
def replyOf (c : UInt64) : Option Reply :=
  if c == 1 then some .recorded else if c == 2 then some .granted
  else if c == 3 then some .reconciled else if c == 4 then some .reused
  else if c == 5 then some .incomplete else if c == 6 then some .held
  else if c == 7 then some .outstanding else if c == 8 then some .unmatched
  else if c == 12 then some (.unendorsed .failed) else if c == 13 then some (.unendorsed .pending)
  else if c == 14 then some (.unendorsed .unknown)
  else if c == 15 then some (.unendorsed .inconsistent)
  else if c == 11 then some (.unendorsed .met) else none

theorem replyOf_code (r : Reply) : replyOf r.code = some r := by
  cases r
  case unendorsed w => cases w <;> rfl
  all_goals rfl

/-- Distinct replies have distinct codes, and no reply has the code 0 of a malformed call. -/
theorem code_inj {a b : Reply} (e : a.code = b.code) : a = b := by
  have := replyOf_code a
  rw [e, replyOf_code] at this
  exact (Option.some.inj this).symm

theorem code_ne_zero (r : Reply) : r.code ≠ 0 := by
  intro e
  have := replyOf_code r
  rw [e] at this
  simp [replyOf] at this

/-! ## Each call -/

theorem observe_word {s : Slot} (r : s.Reach) (o : Observation) :
    observe s.word o.tag = ((observeSlot s o).word, 1) := by
  obtain ⟨op, u⟩ := s
  cases op <;> cases u <;> simp [Slot.Reach] at r <;> cases o <;> decide

theorem gather_word (a : Option Result) (c : Result) :
    gather (accWord a) c.code = accWord (Ledger.gather a c) := by
  rcases a with _ | a
  · cases c <;> decide
  · cases a <;> cases c <;> decide

theorem gather_fold (cs : List Result) (a : Option Result) :
    cs.foldl (fun acc c => gather acc c.code) (accWord a) = accWord (cs.foldl Ledger.gather a) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons, gather_word, ih]

/-- The fold of the checks' codes from 0 gives the code of the worst result. -/
theorem worst_fold (cs : List Result) :
    worstOf (cs.foldl (fun acc c => gather acc c.code) 0) = (summary cs).code := by
  have := gather_fold cs none
  simp only [accWord] at this
  rw [this, summary]
  cases cs.foldl Ledger.gather none with
  | none => rfl
  | some c => cases c <;> rfl

theorem start_word (complete : Bool) :
    start (bit complete) =
      (bit (Tally.start complete).complete, bit (Tally.start complete).duty) := by
  cases complete <;> rfl

theorem tally_word (ra rs va vs : UInt64) (t : Tally) {s : Slot} (r : s.Reach) :
    tally ra rs (bit t.complete) (bit t.duty) va vs s.word =
      (bit (t.add (ra, rs) (va, vs) s).complete, bit (t.add (ra, rs) (va, vs) s).duty) := by
  obtain ⟨c, d⟩ := t
  obtain ⟨op, u⟩ := s
  by_cases on : va = ra ∧ vs = rs
  · obtain ⟨rfl, rfl⟩ := on
    cases c <;> cases d <;> cases op <;> cases u <;> simp_all [Slot.Reach, tally, Tally.add, bit,
      Slot.word, slotOk]
  · cases c <;> cases d <;> cases op <;> cases u <;> simp [Slot.Reach] at r <;>
      simp [tally, Tally.add, bit, Slot.word, slotOk, on]

/-- A proposal on valid words: the reply of `grantReply`, and the words of a grant when it
grants. -/
theorem propose_word (k : UInt64) (o : Option UInt64) {s : Slot} (r : s.Reach) (t : Tally)
    (a : Option Result) :
    propose k (ownerWords o).1 (ownerWords o).2 s.word (bit t.complete) (bit t.duty) (accWord a) =
      if grantReply o s t (a.getD .unknown) = .granted then
        ((ownerWords (some k)).1, (ownerWords (some k)).2, (grantSlot s).word, Reply.granted.code)
      else ((ownerWords o).1, (ownerWords o).2, s.word,
        (grantReply o s t (a.getD .unknown)).code) := by
  obtain ⟨c, d⟩ := t
  obtain ⟨op, u⟩ := s
  rcases o with _ | x <;> rcases a with _ | a <;>
    cases c <;> cases d <;> cases op <;> cases u <;> simp [Slot.Reach] at r <;>
    (try cases a) <;>
    simp [propose, grantReply, ownerWords, accWord, Slot.word, slotOk, ownerOk, worstOf,
      grantSlot, Reply.code, Result.code, bit]

/-- A reconciliation on valid words: the reply of `releaseReply`, and the words of a release when
it reconciles. -/
theorem reconcile_word (k : UInt64) (o : Option UInt64) {s : Slot} (r : s.Reach)
    (a : Option Result) :
    reconcile k (ownerWords o).1 (ownerWords o).2 s.word (accWord a) =
      if releaseReply o k s (a.getD .unknown) = .reconciled then
        ((ownerWords (releaseOwner o k)).1, (ownerWords (releaseOwner o k)).2,
          (releaseSlot s).word, Reply.reconciled.code)
      else ((ownerWords o).1, (ownerWords o).2, s.word,
        (releaseReply o k s (a.getD .unknown)).code) := by
  obtain ⟨op, u⟩ := s
  rcases o with _ | x
  · rcases a with _ | a <;> cases op <;> cases u <;> simp [Slot.Reach] at r <;> (try cases a) <;>
      simp [reconcile, releaseReply, releaseOwner, ownerWords, accWord, Slot.word, slotOk,
        ownerOk, worstOf, releaseSlot, Reply.code, Result.code]
  · by_cases e : x = k
    · subst e
      rcases a with _ | a <;> cases op <;> cases u <;> simp [Slot.Reach] at r <;>
        (try cases a) <;>
        simp [reconcile, releaseReply, releaseOwner, ownerWords, accWord, Slot.word, slotOk,
          ownerOk, worstOf, releaseSlot, Reply.code, Result.code]
    · rcases a with _ | a <;> cases op <;> cases u <;> simp [Slot.Reach] at r <;>
        (try cases a) <;>
        simp [reconcile, releaseReply, releaseOwner, ownerWords, accWord, Slot.word, slotOk,
          ownerOk, worstOf, releaseSlot, Reply.code, Result.code, e]

end Demos.ATC.Ledger.Words
