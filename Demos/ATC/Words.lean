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

/-- The word of a wake category at the word interface: A through I are 0 through 8. -/
def classWord (c : WakeClass) : UInt64 := c.ctorIdx.toUInt64

theorem classWords :
    [WakeClass.A, .B, .C, .D, .E, .F, .G, .H, .I].map classWord = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-- The category of a word at most 8. A larger word gives I, so `wake` tests the bound first. -/
def classOf (w : UInt64) : WakeClass :=
  if w == 0 then .A else if w == 1 then .B else if w == 2 then .C else if w == 3 then .D
  else if w == 4 then .E else if w == 5 then .F else if w == 6 then .G else if w == 7 then .H
  else .I

theorem classOf_classWord (c : WakeClass) : classOf (classWord c) = c := by
  cases c <;> decide

theorem classWord_le (c : WakeClass) : classWord c ≤ 8 := by
  cases c <;> decide

theorem classWord_classOf {w : UInt64} (h : w ≤ 8) : classWord (classOf w) = w := by
  have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by
    rw [UInt64.le_iff_toNat_le] at h
    simp only [← UInt64.toNat_inj]
    simp at h ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `wakeMet` on words, in the same order. The five flags must each be 1 and the two
category words at most 8. Any other word at these positions gives 0. -/
def wake (sameRunway distinctOps distinctAircraft full timeMethod lead following
    startLo startHi nowLo nowHi : UInt64) : UInt64 :=
  if lead ≤ 8 ∧ following ≤ 8 then
    if wakeMet (sameRunway == 1) (distinctOps == 1) (distinctAircraft == 1) (full == 1)
        (timeMethod == 1) (classOf lead) (classOf following) startLo startHi nowLo nowHi
    then 1 else 0
  else 0

/-- The meaning of the answer 1 of `wake`, stated without its code. Each of the five flags
is 1, the category words are those of two categories, the clock bounds are nondecreasing,
and an interval of `FAA.WakeInterval` for the two categories separates every roll start in
`[startLo, startHi]` from every current time in `[nowLo, nowHi]`, all in seconds. -/
def WakeWords (sameRunway distinctOps distinctAircraft full timeMethod lead following
    startLo startHi nowLo nowHi : UInt64) : Prop :=
  sameRunway = 1 ∧ distinctOps = 1 ∧ distinctAircraft = 1 ∧ full = 1 ∧ timeMethod = 1 ∧
  startLo ≤ startHi ∧ startHi ≤ nowLo ∧ nowLo ≤ nowHi ∧
  ∃ l f : WakeClass, classWord l = lead ∧ classWord f = following ∧
    ∃ n, FAA.WakeInterval l f n ∧
      ∀ start now : Rat, (startLo.toNat : Rat) ≤ start → start ≤ startHi.toNat →
        (nowLo.toNat : Rat) ≤ now → now ≤ nowHi.toNat → start + n ≤ now

/-- On ordered windows of words, an interval separates every pair of admitted times exactly
when it separates the latest start from the earliest current time. -/
theorem separated_iff {startLo startHi nowLo nowHi : UInt64} (hs : startLo ≤ startHi)
    (hn : nowLo ≤ nowHi) (n : Nat) :
    (∀ start now : Rat, (startLo.toNat : Rat) ≤ start → start ≤ startHi.toNat →
        (nowLo.toNat : Rat) ≤ now → now ≤ nowHi.toNat → start + n ≤ now) ↔
      startHi.toNat + n ≤ nowLo.toNat := by
  rw [UInt64.le_iff_toNat_le] at hs hn
  constructor
  · intro all
    have h := all startHi.toNat nowLo.toNat (Rat.natCast_le_natCast.mpr hs) Rat.le_refl
      Rat.le_refl (Rat.natCast_le_natCast.mpr hn)
    rwa [← Rat.natCast_add, Rat.natCast_le_natCast] at h
  · intro h start now _ ls en _
    have h' : ((startHi.toNat + n : Nat) : Rat) ≤ nowLo.toNat := Rat.natCast_le_natCast.mpr h
    rw [Rat.natCast_add] at h'
    grind

theorem wakeSeconds_some {lead following : WakeClass} {n : Nat}
    (e : FAA.WakeInterval lead following n) : wakeSeconds lead following ≠ 0 ∧
      (wakeSeconds lead following).toNat = n := by
  have some := (Wake.interval_iff _ _ _).mpr e
  have eq := wakeSeconds_eq lead following
  rw [some] at eq
  change (wakeSeconds lead following).toNat = n at eq
  refine ⟨fun zero => interval_nonzero some ?_, eq⟩
  rw [← eq, zero, UInt64.toNat_zero]

theorem wakeSeconds_none {lead following : WakeClass}
    (e : ∀ n, ¬ FAA.WakeInterval lead following n) : wakeSeconds lead following = 0 := by
  have eq := wakeSeconds_eq lead following
  cases h : Wake.interval lead following with
  | none =>
    rw [h] at eq
    exact UInt64.toNat_inj.mp eq
  | some n => exact absurd ((Wake.interval_iff _ _ _).mp h) (e n)

/-- `wakeMet` over arbitrary flags, without the typed departures of `wakeMet_iff`. -/
theorem wakeMet_true (sameRunway distinctOps distinctAircraft full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) :
    wakeMet sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi = true ↔
      sameRunway = true ∧ distinctOps = true ∧ distinctAircraft = true ∧ full = true ∧
        timeMethod = true ∧ startLo ≤ startHi ∧ startHi ≤ nowLo ∧ nowLo ≤ nowHi ∧
        ∃ n, FAA.WakeInterval lead following n ∧ startHi.toNat + n ≤ nowLo.toNat := by
  unfold wakeMet
  split
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hs, hd⟩, ha⟩, hf⟩, ht⟩, h1⟩, h2⟩, h3⟩ := ok
    simp only [hs, hd, ha, hf, ht, h1, h2, h3, true_and]
    by_cases e : ∃ n, FAA.WakeInterval lead following n
    · obtain ⟨n, e⟩ := e
      obtain ⟨nz, eq⟩ := wakeSeconds_some e
      have unique : ∀ m, FAA.WakeInterval lead following m → m = n := fun m em => by
        have := (Wake.interval_iff _ _ _).mpr em
        rw [(Wake.interval_iff _ _ _).mpr e] at this
        exact (Option.some.inj this).symm
      rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ h2, eq]
      rw [UInt64.le_iff_toNat_le] at h2
      constructor
      · rintro ⟨_, le⟩
        exact ⟨n, e, by omega⟩
      · rintro ⟨m, em, le⟩
        rw [unique m em] at le
        exact ⟨nz, by omega⟩
    · rw [wakeSeconds_none (fun n en => e ⟨n, en⟩)]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff]
      rintro ⟨n, en, _⟩
      exact e ⟨n, en⟩
  · rename_i bad
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at bad
    simp only [Bool.false_eq_true, false_iff]
    grind

theorem beq_one_iff (w : UInt64) : (w == 1) = true ↔ w = 1 := by simp

/-- On every eleven words, 1 exactly when `WakeWords` holds and 0 exactly when it does not. -/
theorem wake_iff (sameRunway distinctOps distinctAircraft full timeMethod lead following
    startLo startHi nowLo nowHi : UInt64) :
    (wake sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi = 1 ↔
      WakeWords sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi) ∧
    (wake sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi = 0 ↔
      ¬ WakeWords sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi) := by
  have one : wake sameRunway distinctOps distinctAircraft full timeMethod lead following
      startLo startHi nowLo nowHi = 1 ↔
      WakeWords sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi := by
    unfold wake WakeWords
    by_cases b : lead ≤ 8 ∧ following ≤ 8
    · rw [ite_eq_left b]
      by_cases m : wakeMet (sameRunway == 1) (distinctOps == 1) (distinctAircraft == 1)
          (full == 1) (timeMethod == 1) (classOf lead) (classOf following) startLo startHi
          nowLo nowHi = true
      · rw [ite_eq_left m]
        simp only [wakeMet_true, beq_one_iff] at m
        obtain ⟨hs, hd, ha, hf, ht, h1, h2, h3, n, e, le⟩ := m
        refine ⟨fun _ => ⟨hs, hd, ha, hf, ht, h1, h2, h3, classOf lead, classOf following,
          classWord_classOf b.1, classWord_classOf b.2, n, e, (separated_iff h1 h3 n).mpr le⟩,
          fun _ => rfl⟩
      · rw [ite_eq_right m]
        simp only [wakeMet_true, beq_one_iff, not_and] at m
        refine ⟨fun h => absurd h (by decide), ?_⟩
        rintro ⟨hs, hd, ha, hf, ht, h1, h2, h3, l, f, rfl, rfl, n, e, sep⟩
        rw [classOf_classWord, classOf_classWord] at m
        exact (m hs hd ha hf ht h1 h2 h3 ⟨n, e, (separated_iff h1 h3 n).mp sep⟩).elim
    · rw [ite_eq_right b]
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rintro ⟨_, _, _, _, _, _, _, _, l, f, rfl, rfl, _⟩
      exact (b ⟨classWord_le l, classWord_le f⟩).elim
  refine ⟨one, ?_⟩
  rw [← one]
  unfold wake
  split
  · split <;> decide
  · decide

/-- On the words of flags and categories, the word of `wakeMet`. -/
theorem wake_word (sameRunway distinctOps distinctAircraft full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) :
    wake (word sameRunway) (word distinctOps) (word distinctAircraft) (word full)
        (word timeMethod) (classWord lead) (classWord following) startLo startHi nowLo nowHi =
      word (wakeMet sameRunway distinctOps distinctAircraft full timeMethod lead following
        startLo startHi nowLo nowHi) := by
  have decode (b : Bool) : (word b == 1) = b := by cases b <;> decide
  simp only [wake, classWord_le, and_self, ite_true, decode, classOf_classWord]
  rfl

/-- The typed encoding of a departure pair: the words of the runway, operation, and aircraft
comparisons, of the procedure flags, and of the categories, then the clock bounds. The answer
is 1 exactly when the typed assessment reports the interval met, which `Wake.assess_iff`
characterizes, and 0 exactly when it does not. -/
theorem wake_assess (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) :
    let q := pair leader follower full timeMethod lead following startLo startHi nowLo nowHi
    let answer := wake (word (decide (leader.runway = follower.runway)))
      (word (decide (leader.operation ≠ follower.operation)))
      (word (decide (leader.aircraft ≠ follower.aircraft))) (word full) (word timeMethod)
      (classWord lead) (classWord following) startLo startHi nowLo nowHi
    (answer = 1 ↔ Wake.assess q = .intervalMet) ∧
    (answer = 1 ↔ q.Valid ∧ ∃ n, FAA.WakeInterval lead following n ∧ Wake.Elapsed q n) ∧
    (answer = 0 ↔ Wake.assess q ≠ .intervalMet) := by
  intro q answer
  have one : answer = 1 ↔ Wake.assess q = .intervalMet := by
    simp only [answer, wake_word, word_eq_one]
    exact wakeMet_iff leader follower full timeMethod lead following startLo startHi nowLo nowHi
  refine ⟨one, one.trans (Wake.assess_iff q), ?_⟩
  simp only [answer, wake_word, word_eq_zero, ← Bool.not_eq_true]
  exact not_congr (wakeMet_iff leader follower full timeMethod lead following startLo startHi
    nowLo nowHi)

/-- For every pair with an interval of `n` seconds and every ordered start window that leaves
room for `n` seconds before the largest word, the answer is 1 when the current time equals the
latest start plus `n` and 0 one second earlier. -/
theorem wake_boundary {lead following : WakeClass} {n : Nat}
    (e : FAA.WakeInterval lead following n) {startLo startHi now : UInt64}
    (hs : startLo ≤ startHi) (room : startHi.toNat + n = now.toNat) :
    wake 1 1 1 1 1 (classWord lead) (classWord following) startLo startHi now now = 1 ∧
    wake 1 1 1 1 1 (classWord lead) (classWord following) startLo startHi (now - 1)
      (now - 1) = 0 := by
  have pos : 0 < n := Nat.pos_of_ne_zero (interval_nonzero ((Wake.interval_iff _ _ _).mpr e))
  have ws : startHi ≤ now - 1 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp
    omega
  have one := (wake_iff 1 1 1 1 1 (classWord lead) (classWord following) startLo startHi
    now now).1
  have zero := (wake_iff 1 1 1 1 1 (classWord lead) (classWord following) startLo startHi
    (now - 1) (now - 1)).2
  refine ⟨one.mpr ⟨rfl, rfl, rfl, rfl, rfl, hs, ?_, UInt64.le_refl _, lead, following, rfl, rfl,
    n, e, (separated_iff hs (UInt64.le_refl _) n).mpr (by omega)⟩, zero.mpr ?_⟩
  · rw [UInt64.le_iff_toNat_le]
    omega
  · rintro ⟨_, _, _, _, _, _, h2, _, l, f, hl, hf, m, em, sep⟩
    have hl' : l = lead := by rw [← classOf_classWord l, hl, classOf_classWord]
    have hf' : f = following := by rw [← classOf_classWord f, hf, classOf_classWord]
    subst hl' hf'
    have em' := (Wake.interval_iff _ _ _).mpr em
    rw [(Wake.interval_iff _ _ _).mpr e] at em'
    cases em'
    have := (separated_iff hs (UInt64.le_refl _) n).mp sep
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)] at this
    simp at this
    omega

end Demos.ATC.Words
