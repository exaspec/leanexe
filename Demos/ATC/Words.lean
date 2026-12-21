module

public import Demos.ATC.Wake
public import Demos.ATC.Safety

@[expose] public section

/-! Fixed-size entry functions. The adapter supplies validated identities,
configuration comparisons and time windows rounded outward to whole seconds.
The theorems relate these inputs to the typed Lean reference. -/

namespace Demos.ATC.Words

/-- A positive answer includes the profile and evidence guards. -/
def crossingMet (valid gap same conditional approved passed due issued reserved : Bool) : Bool :=
  valid && !gap && same && !conditional && approved && passed && !due && !issued && !reserved

theorem crossingMet_check (a : Airport) (p : Plan) (s : State) (c : Crossing) (cond : Bool) :
    crossingMet (decide (p.Valid a)) s.gap (decide (c = p.crossing)) cond
      s.approved s.passed s.readbackDue s.issued s.reserved ↔
    check a p s (.cross c cond) = .accept := by
  simp [crossingMet, check, accept_ite, checkCross_iff]
  grind

theorem crossingMet_iff {p : Plan} {h : History} {s : State}
    (rep : Represents p h s) (a : Airport) (c : Crossing) (cond : Bool) :
    crossingMet (decide (p.Valid a)) s.gap (decide (c = p.crossing)) cond
      s.approved s.passed s.readbackDue s.issued s.reserved ↔
    Policy.Allows a p h (.cross c cond) := by
  rw [← check_iff rep]
  exact crossingMet_check a p s c cond

/-- The words of the only positive answer of `crossing`, in the order of its parameters. -/
def accepting : List UInt64 := [1, 0, 1, 0, 1, 1, 0, 0, 0]

/-- A `Bool` as the verified compiler represents it: 1 for true and 0 for false. -/
def word (b : Bool) : UInt64 := if b then 1 else 0

/-- `crossingMet` on words, in the same order. Each word must be 0 or 1, so a
word above 1 at any position gives 0, as does an input that `crossingMet` rejects. -/
def crossing (valid gap same conditional approved passed due issued reserved : UInt64) : UInt64 :=
  if valid ≤ 1 ∧ gap ≤ 1 ∧ same ≤ 1 ∧ conditional ≤ 1 ∧ approved ≤ 1 ∧ passed ≤ 1 ∧ due ≤ 1 ∧
      issued ≤ 1 ∧ reserved ≤ 1 then
    if crossingMet (valid == 1) (gap == 1) (same == 1) (conditional == 1) (approved == 1)
        (passed == 1) (due == 1) (issued == 1) (reserved == 1) then 1 else 0
  else 0

theorem ne_one_iff {w : UInt64} (h : w ≤ 1) : w ≠ 1 ↔ w = 0 := by
  rw [UInt64.le_iff_toNat_le] at h
  rw [Ne, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
  simp at h ⊢
  omega

/-- Over every word at every position, 1 at `accepting` and 0 elsewhere. -/
theorem crossing_eq (valid gap same conditional approved passed due issued reserved : UInt64) :
    crossing valid gap same conditional approved passed due issued reserved =
      if [valid, gap, same, conditional, approved, passed, due, issued, reserved] = accepting
      then 1 else 0 := by
  unfold crossing
  by_cases h : valid ≤ 1 ∧ gap ≤ 1 ∧ same ≤ 1 ∧ conditional ≤ 1 ∧ approved ≤ 1 ∧ passed ≤ 1 ∧
      due ≤ 1 ∧ issued ≤ 1 ∧ reserved ≤ 1
  · obtain ⟨_, hg, _, hc, _, _, hd, hi, hr⟩ := h
    simp [crossingMet, accepting, ne_one_iff hg, ne_one_iff hc, ne_one_iff hd, ne_one_iff hi,
      ne_one_iff hr, and_assoc, *]
  · simp only [h, ite_false, accepting, List.cons.injEq, and_true]
    rw [ite_eq_right_iff.mpr]
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact absurd (by decide) h

/-- On the words of flags, the word of `crossingMet`. -/
theorem crossing_word (valid gap same conditional approved passed due issued reserved : Bool) :
    crossing (word valid) (word gap) (word same) (word conditional) (word approved)
      (word passed) (word due) (word issued) (word reserved) =
      word (crossingMet valid gap same conditional approved passed due issued reserved) := by
  have bound (b : Bool) : word b ≤ 1 := by cases b <;> decide
  have decode (b : Bool) : (word b == 1) = b := by cases b <;> decide
  simp only [crossing, bound, and_self, ite_true, decode]
  rfl

theorem word_eq_one (b : Bool) : word b = 1 ↔ b = true := by cases b <;> decide

theorem word_eq_zero (b : Bool) : word b = 0 ↔ b = false := by cases b <;> decide

/-- The arguments are the words of plan validity at the airport, the gap flag,
the identity of the proposed movement with the planned crossing, issuer included,
the proposal's traffic condition, and the remaining state flags. On every
state, the answer is 1 exactly when the typed checker accepts the proposal. -/
theorem crossing_check (a : Airport) (p : Plan) (s : State) (c : Crossing) (cond : Bool) :
    crossing (word (decide (p.Valid a))) (word s.gap) (word (decide (c = p.crossing))) (word cond)
      (word s.approved) (word s.passed) (word s.readbackDue) (word s.issued) (word s.reserved) = 1 ↔
    check a p s (.cross c cond) = .accept := by
  rw [crossing_word, word_eq_one, crossingMet_check]

/-- On a state that represents a history, 1 exactly when the policy allows the
crossing and 0 exactly when it does not. -/
theorem crossing_iff {p : Plan} {h : History} {s : State} (rep : Represents p h s)
    (a : Airport) (c : Crossing) (cond : Bool) :
    (crossing (word (decide (p.Valid a))) (word s.gap) (word (decide (c = p.crossing)))
      (word cond) (word s.approved) (word s.passed) (word s.readbackDue) (word s.issued)
      (word s.reserved) = 1 ↔ Policy.Allows a p h (.cross c cond)) ∧
    (crossing (word (decide (p.Valid a))) (word s.gap) (word (decide (c = p.crossing)))
      (word cond) (word s.approved) (word s.passed) (word s.readbackDue) (word s.issued)
      (word s.reserved) = 0 ↔ ¬ Policy.Allows a p h (.cross c cond)) := by
  rw [crossing_word, word_eq_one, word_eq_zero, crossingMet_iff rep, ← Bool.not_eq_true,
    crossingMet_iff rep]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- After every finite input stream under a fixed plan, the journal is safe and
the answer on the state's flags is 1 exactly when the policy allows the crossing
on that journal. -/
theorem crossing_reachable (a : Airport) (p : Plan) (inputs : List Input) (c : Crossing)
    (cond : Bool) :
    let s := run a p inputs
    Safe a p (journal a p inputs) ∧
    (crossing (word (decide (p.Valid a))) (word s.gap) (word (decide (c = p.crossing)))
      (word cond) (word s.approved) (word s.passed) (word s.readbackDue) (word s.issued)
      (word s.reserved) = 1 ↔ Policy.Allows a p (journal a p inputs) (.cross c cond)) := by
  obtain ⟨safe, eq⟩ := run_sound a p inputs
  refine ⟨safe, ?_⟩
  rw [eq]
  exact (crossing_iff (replay_represents p _) a c cond).1

/-- Every valid plan has a reachable state whose words for the planned
unconditional crossing are `accepting`, with answer 1 and the policy's approval. -/
theorem crossing_positive {a : Airport} {p : Plan} (valid : p.Valid a) :
    let inputs := [.observe (.verbalCross p), .observe (.passed p.behind p.crossing.point)]
    let s := run a p inputs
    [word (decide (p.Valid a)), word s.gap, word (decide (p.crossing = p.crossing)), word false,
      word s.approved, word s.passed, word s.readbackDue, word s.issued, word s.reserved] =
      accepting ∧
    crossing (word (decide (p.Valid a))) (word s.gap) (word (decide (p.crossing = p.crossing)))
      (word false) (word s.approved) (word s.passed) (word s.readbackDue) (word s.issued)
      (word s.reserved) = 1 ∧
    Policy.Allows a p (journal a p inputs) (.cross p.crossing false) := by
  have ok := crossing_possible valid
  refine ⟨?_, (crossing_check a p _ _ _).mpr ok, ?_⟩
  · simp [run, initial, step, update, valid, word, accepting]
  · rw [← check_iff (replay_represents p _), ← (run_sound a p _).2]
    exact ok

/-- Zero is an unsupported pair and cannot grant a positive result. -/
def wakeSeconds (lead following : WakeClass) : UInt64 :=
  if following == .A then 0
  else if lead == .A then 180
  else if lead == .B || lead == .D then 120
  else if lead == .C then
    if following == .B || following == .C || following == .D then 0 else 120
  else if lead == .E && following == .I then 120
  else 0

theorem wakeSeconds_eq (l f : WakeClass) :
    (wakeSeconds l f).toNat = (Wake.interval l f).getD 0 := by
  cases l <;> cases f <;> decide +kernel

/-- Check order before subtracting. Adding the minimum to the latest
start could overflow even when every input is a valid word. -/
def wakeMet (sameRunway distinctOps distinctAircraft full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) : Bool :=
  if sameRunway && distinctOps && distinctAircraft && full && timeMethod &&
      startLo ≤ startHi && startHi ≤ nowLo && nowLo ≤ nowHi then
    let n := wakeSeconds lead following
    n != 0 && n ≤ nowLo - startHi
  else false

def pair (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) : Wake.Pair :=
  ⟨leader, follower, lead, following, full, timeMethod,
    ⟨startLo.toNat, startHi.toNat⟩, ⟨nowLo.toNat, nowHi.toNat⟩⟩

theorem interval_nonzero {lead following : WakeClass} {n : Nat}
    (e : Wake.interval lead following = some n) : n ≠ 0 := by
  have h := (Wake.interval_iff _ _ _).mp e
  unfold FAA.WakeInterval at h
  grind

/-- Equivalence includes out-of-order clocks, unknown pairs and the entire
UInt64 range. A negative result can mean hold or refer. -/
theorem wakeMet_iff (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) :
    wakeMet (decide (leader.runway = follower.runway))
      (decide (leader.operation ≠ follower.operation))
      (decide (leader.aircraft ≠ follower.aircraft))
      full timeMethod lead following startLo startHi nowLo nowHi ↔
    Wake.assess (pair leader follower full timeMethod lead following startLo startHi nowLo nowHi)
      = .intervalMet := by
  unfold wakeMet Wake.assess
  simp only [pair, Wake.Pair.Valid, Rat.natCast_le_natCast, Bool.and_eq_true,
    decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split
  · rename_i ok
    have hle : startHi ≤ nowLo := by rw [UInt64.le_iff_toNat_le]; exact ok.1.2
    rw [ite_eq_left (by grind)]
    cases e : Wake.interval lead following with
    | none =>
      have hz : wakeSeconds lead following = 0 := by
        have eq := wakeSeconds_eq lead following
        rw [e] at eq
        change (wakeSeconds lead following).toNat = 0 at eq
        exact UInt64.toNat_inj.mp eq
      simp [hz]
    | some n =>
      have ne := interval_nonzero e
      have eq := wakeSeconds_eq lead following
      rw [e] at eq
      change (wakeSeconds lead following).toNat = n at eq
      have nz : wakeSeconds lead following ≠ 0 := by
        intro zero
        rw [zero, UInt64.toNat_zero] at eq
        exact ne eq.symm
      simp [nz, UInt64.toNat_sub_of_le _ _ hle, eq,
        ← Rat.natCast_add, Rat.natCast_le_natCast]
      omega
  · rw [ite_eq_right (by grind)]
    simp

end Demos.ATC.Words
