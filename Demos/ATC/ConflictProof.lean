module

public import Demos.ATC.Conflict
public import Demos.ATC.VortexProof

@[expose] public section

namespace Demos.ATC.Conflict

theorem mul_exact {x y : UInt64} (hx : x ≤ 4294967295) (hy : y ≤ 4294967295) :
    (x * y).toNat = x.toNat * y.toNat := by
  simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat] at hx hy
  have := Nat.mul_le_mul hx hy
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]

/-- A constant-speed approach. -/
def track (d v : UInt64) : Rat → Rat := fun s => d.toNat - v.toNat * s

theorem track_world {b : Bounds} {d v g : UInt64}
    (hd : b.dLo ≤ d ∧ d ≤ b.dHi) (hv : b.vLo ≤ v ∧ v ≤ b.vHi) (hg : b.gLo ≤ g ∧ g ≤ b.gHi) :
    World b (track d v) g.toNat := by
  simp only [UInt64.le_iff_toNat_le] at hd hv hg
  have cast {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ n := Rat.natCast_le_natCast.mpr h
  refine ⟨?_, ?_, cast hg.1, cast hg.2⟩
  · have := cast hd.1; have := cast hd.2
    simp only [track]; constructor <;> grind
  · intro s t _ st
    have pos : (0 : Rat) ≤ t - s := by grind
    have lo := Rat.mul_le_mul_of_nonneg_right (cast hv.1) pos
    have hi := Rat.mul_le_mul_of_nonneg_right (cast hv.2) pos
    simp only [track]; constructor <;> grind

theorem inhabited_iff (b : Bounds) :
    (∃ r c, World b r c) ↔ b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi := by
  constructor
  · rintro ⟨r, c, w⟩
    simp only [UInt64.le_iff_toNat_le, ← Rat.natCast_le_natCast]
    have one := w.speed 0 1 (by grind) (by grind)
    exact ⟨Rat.le_trans w.start.1 w.start.2, by grind, Rat.le_trans w.gap.1 w.gap.2⟩
  · rintro ⟨d, v, g⟩
    exact ⟨_, _, track_world ⟨UInt64.le_refl _, d⟩ ⟨UInt64.le_refl _, v⟩ ⟨UInt64.le_refl _, g⟩⟩

theorem not_separated {r : Rat → Rat} {c : Rat} : ¬ Separated r c ↔ Conflicting r c := by
  simp only [Separated, Conflicting, Classical.not_forall, Rat.not_le]
  constructor
  · rintro ⟨s, h0, h1, h⟩; exact ⟨s, h0, h1, h⟩
  · rintro ⟨s, h0, h1, h⟩; exact ⟨s, h0, h1, h⟩

theorem separated_iff (b : Bounds) (ok : b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi) :
    (∀ r c, World b r c → Separated r c) ↔ b.gHi.toNat * b.vHi.toNat ≤ b.dLo.toNat := by
  constructor
  · intro h
    have w := track_world (b := b) (d := b.dLo) (v := b.vHi) (g := b.gHi)
      ⟨UInt64.le_refl _, ok.1⟩ ⟨ok.2.1, UInt64.le_refl _⟩ ⟨ok.2.2, UInt64.le_refl _⟩
    have := h _ _ w _ (Rat.natCast_nonneg) Rat.le_refl
    rw [← Rat.natCast_le_natCast, Rat.natCast_mul]
    simp only [track] at this
    grind
  · intro h r c w s s0 sc
    rw [← Rat.natCast_le_natCast, Rat.natCast_mul] at h
    have move := (w.speed 0 s Rat.le_refl s0).2
    have v0 : (0 : Rat) ≤ b.vHi.toNat := Rat.natCast_nonneg
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans sc w.gap.2) v0
    have := w.start.1
    grind

theorem conflicting_iff (b : Bounds) (ok : b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi) :
    (∀ r c, World b r c → Conflicting r c) ↔ b.dHi.toNat < b.gLo.toNat * b.vLo.toNat := by
  constructor
  · intro h
    have w := track_world (b := b) (d := b.dHi) (v := b.vLo) (g := b.gLo)
      ⟨ok.1, UInt64.le_refl _⟩ ⟨UInt64.le_refl _, ok.2.1⟩ ⟨UInt64.le_refl _, ok.2.2⟩
    obtain ⟨s, _, sc, neg⟩ := h _ _ w
    have v0 : (0 : Rat) ≤ b.vLo.toNat := Rat.natCast_nonneg
    have := Rat.mul_le_mul_of_nonneg_left sc v0
    rw [← Rat.natCast_lt_natCast, Rat.natCast_mul]
    simp only [track] at neg
    grind
  · intro h r c w
    rw [← Rat.natCast_lt_natCast, Rat.natCast_mul] at h
    have g0 : (0 : Rat) ≤ b.gLo.toNat := Rat.natCast_nonneg
    refine ⟨b.gLo.toNat, g0, w.gap.1, ?_⟩
    have move := (w.speed 0 _ Rat.le_refl g0).1
    have := w.start.2
    grind

instance (b : Bounds) : Decidable b.Fits := inferInstanceAs (Decidable (_ ∧ _))

theorem approach_word (b : Bounds) :
    approach b.dLo b.dHi b.vLo b.vHi b.gLo b.gHi =
      if b.Fits then
        if b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi then
          if b.gHi * b.vHi ≤ b.dLo then 1 else if b.dHi < b.gLo * b.vLo then 2 else 4
        else 5
      else 0 := rfl

theorem motion_safe (b : Bounds) :
    (Reading.motion b).assess = 1 ↔ (Reading.motion b).Safe := by
  simp only [Reading.assess, Reading.Safe, approach_word, inhabited_iff]
  by_cases f : b.Fits
  · by_cases ok : b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi
    · rw [separated_iff b ok, ← mul_exact f.2.2.2.2.2 f.2.2.2.1, ← UInt64.le_iff_toNat_le,
        ite_eq_left f, ite_eq_left ok]
      by_cases h : b.gHi * b.vHi ≤ b.dLo
      · rw [ite_eq_left h]; exact ⟨fun _ => ⟨f, ok, h⟩, fun _ => rfl⟩
      · rw [ite_eq_right h]
        refine ⟨fun e => ?_, fun e => absurd e.2.2 h⟩
        split at e <;> exact absurd e (by decide)
    · rw [ite_eq_left f, ite_eq_right ok]
      exact ⟨fun e => absurd e (by decide), fun e => absurd e.2.1 ok⟩
  · rw [ite_eq_right f]
    exact ⟨fun e => absurd e (by decide), fun e => absurd e.1 f⟩

theorem motion_unsafe (b : Bounds) :
    (Reading.motion b).assess = 2 ↔ (Reading.motion b).Unsafe := by
  simp only [Reading.assess, Reading.Unsafe, approach_word, inhabited_iff]
  by_cases f : b.Fits
  · by_cases ok : b.dLo ≤ b.dHi ∧ b.vLo ≤ b.vHi ∧ b.gLo ≤ b.gHi
    · rw [conflicting_iff b ok, ← mul_exact f.2.2.2.2.1 f.2.2.1, ← UInt64.lt_iff_toNat_lt,
        ite_eq_left f, ite_eq_left ok]
      by_cases h : b.gHi * b.vHi ≤ b.dLo
      · have a := UInt64.le_iff_toNat_le.mp h
        rw [mul_exact f.2.2.2.2.2 f.2.2.2.1] at a
        have p := Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp ok.2.2) (UInt64.le_iff_toNat_le.mp ok.2.1)
        have d := UInt64.le_iff_toNat_le.mp ok.1
        have no : ¬ b.dHi < b.gLo * b.vLo := by
          rw [UInt64.lt_iff_toNat_lt, mul_exact f.2.2.2.2.1 f.2.2.1]; omega
        rw [ite_eq_left h]
        exact ⟨fun e => absurd e (by decide), fun e => absurd e.2.2 no⟩
      · rw [ite_eq_right h]
        by_cases g : b.dHi < b.gLo * b.vLo
        · rw [ite_eq_left g]; exact ⟨fun _ => ⟨f, ok, g⟩, fun _ => rfl⟩
        · rw [ite_eq_right g]
          exact ⟨fun e => absurd e (by decide), fun e => absurd e.2.2 g⟩
    · rw [ite_eq_left f, ite_eq_right ok]
      exact ⟨fun e => absurd e (by decide), fun e => absurd e.2.1 ok⟩
  · rw [ite_eq_right f]
    exact ⟨fun e => absurd e (by decide), fun e => absurd e.1 f⟩

theorem events_safe (s₀ s₁ t₀ t₁ : UInt64) :
    (Reading.events s₀ s₁ t₀ t₁).assess = 1 ↔ (Reading.events s₀ s₁ t₀ t₁).Safe := by
  have h := (Vortex.elapsed_exact s₀ s₁ t₀ t₁ 0).2.1
  have zero : ((0 : UInt64).toNat : Rat) = 0 := rfl
  simpa only [Reading.assess, Reading.Safe, zero, Rat.add_zero] using h

theorem events_unsafe (s₀ s₁ t₀ t₁ : UInt64) :
    (Reading.events s₀ s₁ t₀ t₁).assess = 2 ↔ (Reading.events s₀ s₁ t₀ t₁).Unsafe := by
  have h := (Vortex.elapsed_exact s₀ s₁ t₀ t₁ 0).2.2.1
  have zero : ((0 : UInt64).toNat : Rat) = 0 := rfl
  simpa only [Reading.assess, Reading.Unsafe, zero, Rat.add_zero] using h

theorem orders_one (e f : UInt64) : orders e f = 1 ↔ ¬(e = 5 ∨ f = 5) ∧ (e = 1 ∨ f = 1) := by
  unfold orders; repeat' split
  all_goals grind

theorem orders_two (e f : UInt64) : orders e f = 2 ↔ e = 2 ∧ f = 2 := by
  unfold orders; repeat' split
  all_goals grind

/-- Two comparisons over windows with no common variable.  Some pair of times fits, and in
every pair one order holds, exactly when one order holds in every pair. -/
theorem orders_exact {e f : UInt64} {W V : Rat → Rat → Prop}
    (e5 : e = 5 ↔ ¬∃ s t, W s t) (e1 : e = 1 ↔ (∃ s t, W s t) ∧ ∀ s t, W s t → s ≤ t)
    (e2 : e = 2 ↔ (∃ s t, W s t) ∧ ∀ s t, W s t → t < s)
    (f5 : f = 5 ↔ ¬∃ s t, V s t) (f1 : f = 1 ↔ (∃ s t, V s t) ∧ ∀ s t, V s t → s ≤ t)
    (f2 : f = 2 ↔ (∃ s t, V s t) ∧ ∀ s t, V s t → t < s) :
    (orders e f = 1 ↔ (∃ x y z w, W x y ∧ V z w) ∧ ∀ x y z w, W x y → V z w → x ≤ y ∨ z ≤ w) ∧
    (orders e f = 2 ↔ (∃ x y z w, W x y ∧ V z w) ∧ ∀ x y z w, W x y → V z w → y < x ∧ w < z) := by
  rw [orders_one, orders_two]
  constructor
  · constructor
    · rintro ⟨n5, one⟩
      obtain ⟨s, t, ws⟩ := Classical.byContradiction fun c => n5 (Or.inl (e5.mpr c))
      obtain ⟨u, v, vu⟩ := Classical.byContradiction fun c => n5 (Or.inr (f5.mpr c))
      refine ⟨⟨s, t, u, v, ws, vu⟩, fun x y z w wx vz => ?_⟩
      rcases one with h | h
      · exact Or.inl ((e1.mp h).2 x y wx)
      · exact Or.inr ((f1.mp h).2 z w vz)
    · rintro ⟨⟨x, y, z, w, wx, vz⟩, all⟩
      refine ⟨fun h => h.elim (fun h => e5.mp h ⟨x, y, wx⟩) (fun h => f5.mp h ⟨z, w, vz⟩), ?_⟩
      refine Classical.byContradiction fun c => ?_
      have a : ¬ ∀ s t, W s t → s ≤ t := fun h => c (Or.inl (e1.mpr ⟨⟨x, y, wx⟩, h⟩))
      have b : ¬ ∀ s t, V s t → s ≤ t := fun h => c (Or.inr (f1.mpr ⟨⟨z, w, vz⟩, h⟩))
      simp only [Classical.not_forall, Rat.not_le] at a b
      obtain ⟨s, t, ws, ts⟩ := a
      obtain ⟨u, v, vu, uv⟩ := b
      rcases all s t u v ws vu with h | h
      · exact Rat.not_le.mpr ts h
      · exact Rat.not_le.mpr uv h
  · constructor
    · rintro ⟨h, g⟩
      obtain ⟨⟨s, t, ws⟩, ae⟩ := e2.mp h
      obtain ⟨⟨u, v, vu⟩, af⟩ := f2.mp g
      exact ⟨⟨s, t, u, v, ws, vu⟩, fun x y z w wx vz => ⟨ae x y wx, af z w vz⟩⟩
    · rintro ⟨⟨x, y, z, w, wx, vz⟩, all⟩
      exact ⟨e2.mpr ⟨⟨x, y, wx⟩, fun s t ws => (all s t z w ws vz).1⟩,
        f2.mpr ⟨⟨z, w, vz⟩, fun u v vu => (all x y u v wx vu).2⟩⟩

theorem either_exact (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : UInt64) :
    ((Reading.either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁).assess = 1 ↔
      (Reading.either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁).Safe) ∧
    ((Reading.either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁).assess = 2 ↔
      (Reading.either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁).Unsafe) := by
  have e := Vortex.elapsed_exact a₀ a₁ b₀ b₁ 0
  have f := Vortex.elapsed_exact c₀ c₁ d₀ d₁ 0
  have zero : ((0 : UInt64).toNat : Rat) = 0 := rfl
  simp only [Vortex.Timing, zero, Rat.add_zero] at e f
  exact orders_exact e.1 e.2.1 e.2.2.1 f.1 f.2.1 f.2.2.1

theorem reading_safe (r : Reading) : r.assess = 1 ↔ r.Safe := by
  cases r with
  | motion b => exact motion_safe b
  | events => exact events_safe ..
  | either => exact (either_exact ..).1

theorem reading_unsafe (r : Reading) : r.assess = 2 ↔ r.Unsafe := by
  cases r with
  | motion b => exact motion_unsafe b
  | events => exact events_unsafe ..
  | either => exact (either_exact ..).2

/-! ## Folds -/

theorem finding_cases (c : UInt64) :
    finding c = 1 ∨ finding c = 2 ∨ finding c = 3 ∨ finding c = 4 := by
  unfold finding; split <;> grind

theorem finding_one (c : UInt64) : finding c = 1 ↔ c = 1 := by unfold finding; grind
theorem finding_two (c : UInt64) : finding c = 2 ↔ c = 2 := by unfold finding; grind
theorem finding_idem (c : UInt64) : finding (finding c) = finding c := by unfold finding; grind

theorem reading_word (a c : UInt64) :
    reading a c = 1 ∨ reading a c = 2 ∨ reading a c = 3 ∨ reading a c = 4 := by
  have := finding_cases c
  unfold reading; grind

theorem reading_one {a c : UInt64} (h : a ≠ 0) : reading a c = 1 ↔ a = 1 ∧ c = 1 := by
  have := finding_one a; have := finding_one c
  unfold reading; grind

theorem reading_two {a c : UInt64} (h : a ≠ 0) : reading a c = 2 ↔ a = 2 ∧ c = 2 := by
  have := finding_two a; have := finding_two c
  unfold reading; grind

theorem fold_readings (rs : List Reading) (a : UInt64) (h : a ≠ 0) :
    (rs.foldl (fun a r => reading a r.assess) a = 1 ↔ a = 1 ∧ ∀ r ∈ rs, r.Safe) ∧
    (rs.foldl (fun a r => reading a r.assess) a = 2 ↔ a = 2 ∧ ∀ r ∈ rs, r.Unsafe) := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih =>
    have ne : reading a r.assess ≠ 0 := by have := reading_word a r.assess; grind
    have := ih _ ne
    simp only [List.foldl_cons, List.forall_mem_cons, this, reading_one h, reading_two h,
      reading_safe, reading_unsafe, and_assoc, and_self]

theorem pair_exact (p : Pair) : (p.assess = 1 ↔ p.Safe) ∧ (p.assess = 2 ↔ p.Unsafe) := by
  obtain ⟨id, rs⟩ := p
  cases rs with
  | nil => simp [Pair.assess, Pair.Safe, Pair.Unsafe]
  | cons r rs =>
    have first : reading 0 r.assess = finding r.assess := by simp [reading]
    have ne : finding r.assess ≠ 0 := by have := finding_cases r.assess; grind
    have := fold_readings rs _ ne
    simp only [Pair.assess, Pair.Safe, Pair.Unsafe, List.foldl_cons, first, this, finding_one,
      finding_two, reading_safe, reading_unsafe, List.forall_mem_cons, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, and_self]

/-- The state after a prefix of the roster. -/
structure Tells (complete : UInt64) (ps : List Pair) (s : UInt64 × UInt64) : Prop where
  word : finding s.1 = s.1
  quiet : s.1 = 1 ↔ complete = 1 ∧ ∀ p ∈ ps, p.Safe
  alert : s.1 = 2 ↔ ∃ p ∈ ps, p.Unsafe
  names : s.1 = 2 → ∃ p ∈ ps, p.id = s.2 ∧ p.Unsafe

theorem Tells.step {complete : UInt64} {ps : List Pair} {s : UInt64 × UInt64}
    (h : Tells complete ps s) (p : Pair) :
    Tells complete (ps ++ [p]) (gather s.1 s.2 p.assess p.id) := by
  obtain ⟨safe, bad⟩ := pair_exact p
  obtain ⟨word, quiet, alert, names⟩ := h
  have cs := finding_cases s.1
  have cp := finding_cases p.assess
  have p1 := finding_one p.assess
  have p2 := finding_two p.assess
  have idem := finding_idem p.assess
  have ranks : rank s.1 < rank p.assess ∨ ¬ rank s.1 < rank p.assess := Classical.em _
  constructor
  · unfold gather; split <;> simp [idem, word]
  · simp only [List.mem_append, List.mem_singleton]
    unfold gather rank; grind
  · simp only [List.mem_append, List.mem_singleton]
    unfold gather rank; grind
  · simp only [List.mem_append, List.mem_singleton]
    unfold gather rank; grind

theorem Tells.init (complete : UInt64) : Tells complete [] (start complete) := by
  unfold start
  constructor <;> split <;> simp_all [finding]

theorem Tells.fold {complete : UInt64} (ps qs : List Pair) (s : UInt64 × UInt64)
    (h : Tells complete ps s) :
    Tells complete (ps ++ qs) (qs.foldl (fun s p => gather s.1 s.2 p.assess p.id) s) := by
  induction qs generalizing ps s with
  | nil => simpa using h
  | cons q qs ih => simpa using ih _ _ (h.step q)

theorem verdict_tells (complete : UInt64) (ps : List Pair) :
    Tells complete ps (verdict complete ps) := by
  simpa [verdict] using Tells.fold [] ps _ (Tells.init complete)

/-- Quiet exactly when the roster is complete and every reading of every pair keeps the
movements apart. -/
theorem quiet_iff (complete : UInt64) (ps : List Pair) :
    (verdict complete ps).1 = 1 ↔ complete = 1 ∧ ∀ p ∈ ps, p.Safe :=
  (verdict_tells complete ps).quiet

/-- Alert exactly when some pair conflicts under every reading and every admitted movement. -/
theorem alert_iff (complete : UInt64) (ps : List Pair) :
    (verdict complete ps).1 = 2 ↔ ∃ p ∈ ps, p.Unsafe :=
  (verdict_tells complete ps).alert

/-- The second word of an alert names such a pair. -/
theorem alert_names (complete : UInt64) (ps : List Pair) (h : (verdict complete ps).1 = 2) :
    ∃ p ∈ ps, p.id = (verdict complete ps).2 ∧ p.Unsafe :=
  (verdict_tells complete ps).names h

/-- Silence rules out an actual conflict.  If the actual motion and clear time of a listed pair
fit one of its readings, the aircraft stays short of the line until the other mover is clear. -/
theorem silence {complete : UInt64} {ps : List Pair} (h : (verdict complete ps).1 = 1)
    {p : Pair} (mem : p ∈ ps) {b : Bounds} (r : Reading.motion b ∈ p.readings)
    {remaining : Rat → Rat} {clear : Rat} (actual : World b remaining clear) :
    Separated remaining clear :=
  (((quiet_iff complete ps).mp h).2 p mem).2 _ r |>.2.2 _ _ actual

/-- Both answers occur, so neither theorem holds for want of cases.  The last three use
`either`: the second order holds, both fail, and the windows leave both open. -/
theorem reachable :
    (verdict 1 [⟨7, [.motion ⟨2000000, 2000000, 200, 250, 5000, 8000⟩]⟩]).1 = 1 ∧
    verdict 1 [⟨7, [.motion ⟨500000, 600000, 200, 250, 15000, 35000⟩]⟩] = (2, 7) ∧
    verdict 0 [] = (3, 0) ∧
    (verdict 1 [⟨8, [.either 20000 30000 10000 25000 5000 9000 10000 12000]⟩]).1 = 1 ∧
    verdict 1 [⟨8, [.either 20000 30000 5000 9000 20000 30000 5000 9000]⟩] = (2, 8) ∧
    (verdict 1 [⟨8, [.either 20000 30000 25000 40000 5000 9000 8000 12000]⟩]).1 = 4 := by
  decide +kernel

#print axioms quiet_iff
#print axioms alert_iff
#print axioms alert_names
#print axioms silence
#print axioms reachable

end Demos.ATC.Conflict
