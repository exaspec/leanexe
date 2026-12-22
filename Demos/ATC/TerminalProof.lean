module

public import Demos.ATC.Terminal

@[expose] public section

/-! Each call on words returns the specification's results for the words of every typed row, and
its malformed result, with the mask of the words out of range, for all other words. -/

namespace Demos.ATC.Terminal

/-! Codes. -/

theorem eand_code (a b : Ev) : eand a.code b.code = (a.and b).code := by
  cases a <;> cases b <;> rfl

theorem eor_code (a b : Ev) : eor a.code b.code = (a.or b).code := by
  cases a <;> cases b <;> rfl

theorem enot_code (a : Ev) : enot a.code = a.not.code := by cases a <;> rfl

theorem ebool_code (b : Bool) : ebool b = (Ev.ofBool b).code := by cases b <;> rfl

theorem need_code (a : Ev) : need a.code = a.need.code := by cases a <;> rfl

theorem gate_code (a : Ev) (f : Finding) : gate a.code f.code = (a.gate f).code := by
  cases a <;> cases f <;> rfl

theorem gate_outside (a : Ev) : gate a.code 4 = (a.gate .outside).code := gate_code a .outside

theorem join_code (a b : Finding) : join a.code b.code = (a.join b).code := by
  cases a <;> cases b <;> rfl

theorem join_zero (a : Finding) : join a.code 0 = (a.join .na).code := join_code a .na

theorem busy_code (a : Airspace) : busy a.code = a.busy.code := by cases a <;> rfl

theorem pairs_code (x y : Maneuver) (o : Ev) :
    pairs x.code y.code o.code = (pairing x y o).code := by
  cases x <;> cases y <;> cases o <;> rfl

theorem applies_code (r : Radar) :
    applies r.service.code r.vfrRotor.code r.otherRotor.code = r.applies.code := by
  rcases r with ⟨s, _, _, _, _, _, _, _, _, _, _, _, a, b⟩
  cases s <;> cases a <;> cases b <;> rfl

theorem uses_code (r : Radar) (k : Separation) : uses r.method.code k.code = (r.uses k).code := by
  rcases r with ⟨_, m⟩
  cases m <;> cases k <;> rfl

theorem uses_visual (r : Radar) : uses r.method.code 1 = (r.uses .visual).code :=
  uses_code r .visual

theorem uses_vertical (r : Radar) : uses r.method.code 2 = (r.uses .vertical).code :=
  uses_code r .vertical

theorem uses_target (r : Radar) : uses r.method.code 3 = (r.uses .target).code :=
  uses_code r .target

theorem asMethod_code (f : Finding) : asMethod f.code = f.asMethod.code := by cases f <;> rfl

theorem basicOr_code (s : Service) (f : Finding) :
    basicOr s.code f.code = (if s = .basic then f else .outside).code := by
  cases s <;> rfl

theorem paths_ne (p : Paths) : (p.code != 0) = (p.controller || p.pilot) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem bad_top (w : UInt64) : bad w top = 0 := by
  have := w.toNat_lt
  simp only [bad, top, UInt64.lt_iff_toNat_lt]
  simp only [UInt64.reduceToNat, ite_eq_right_iff]
  omega

theorem bad_ev (e : Ev) : bad e.code 2 = 0 := by cases e <;> rfl

theorem bad_airspace (a : Airspace) : bad a.code 4 = 0 := by cases a <;> rfl

theorem bad_maneuver (m : Maneuver) : bad m.code 4 = 0 := by cases m <;> rfl

theorem bad_service (s : Service) : bad s.code 5 = 0 := by cases s <;> rfl

theorem bad_separation (s : Separation) : bad s.code 3 = 0 := by cases s <;> rfl

theorem bad_finding (f : Finding) : bad f.code 4 = 0 := by cases f <;> rfl

theorem bad_paths (p : Paths) : bad p.code 3 = 0 := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-! The rows. -/

theorem visual_row (v : Visual) : v.call = results v.findings := by
  simp only [Visual.call, visual, results, Visual.findings, Visual.excluded, bad_ev, bad_top,
    bad_airspace, need_code, join_zero, join_code, eand_code, eor_code, enot_code, ebool_code,
    busy_code, verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem tower_row (t : Tower) : t.call = results t.findings := by
  simp only [Tower.call, tower, results, Tower.findings, bad_ev, need_code, gate_code, join_zero,
    join_code, enot_code, verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem pilot_row (p : Pilot) : p.call = results p.findings := by
  simp only [Pilot.call, pilot, results, Pilot.findings, bad_ev, bad_top, bad_paths, need_code,
    gate_code, join_zero, join_code, eand_code, ebool_code, paths_ne, verdictOf, findingsWord,
    List.foldr_cons, List.foldr_nil]
  rfl

theorem wake_row (w : Wake) : w.call = results w.findings := by
  simp only [Wake.call, wake, results, Wake.findings, bad_ev, need_code, gate_code, join_zero,
    verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem advisory_row (r : Advisory) : r.call = results r.findings := by
  simp only [Advisory.call, advisory, results, Advisory.findings, Advisory.parallel, bad_ev,
    bad_top, bad_maneuver, need_code, gate_code, join_zero, join_code, eand_code, enot_code,
    ebool_code, pairs_code, verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem multiple_row (m : Multiple) : m.call = results m.findings := by
  simp only [Multiple.call, multiple, results, Multiple.findings, Multiple.close, Multiple.wide,
    bad_ev, bad_top, need_code, gate_code, gate_outside, join_zero, join_code, eand_code,
    ebool_code, verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem overtake_row (o : Overtake) : o.call = results o.findings := by
  simp only [Overtake.call, overtake, results, Overtake.findings, Overtake.applies, bad_ev,
    bad_top, need_code, gate_code, gate_outside, join_zero, join_code, eand_code, eor_code,
    enot_code, ebool_code, verdictOf, findingsWord, List.foldr_cons, List.foldr_nil]
  rfl

theorem radar_row (r : Radar) : r.call = results r.findings := by
  simp only [Radar.call, radar, results, Radar.findings, Radar.close, bad_ev, bad_top,
    bad_service, bad_separation, bad_finding, need_code, gate_code, join_zero, join_code,
    eand_code, eor_code, enot_code, ebool_code, applies_code, uses_visual, uses_vertical,
    uses_target, asMethod_code, basicOr_code, verdictOf, findingsWord, List.foldr_cons,
    List.foldr_nil]
  rfl

/-! Words of digits. -/

/-- The number whose base-`b` digits are `cs`, the first the least significant. -/
def packB (b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + b * packB b cs

theorem packB_lt (b : Nat) (cs : List Nat) (h : ∀ c ∈ cs, c < b) :
    packB b cs < b ^ cs.length := by
  induction cs with
  | nil => simp [packB]
  | cons c cs ih =>
    have hc := h c (by simp)
    have hp := ih (fun x hx => h x (by simp [hx]))
    have h1 : b * (packB b cs + 1) ≤ b * b ^ cs.length := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_succ] at h1
    simp only [packB, List.length_cons, Nat.pow_succ']
    omega

theorem packB_div (b : Nat) (cs : List Nat) (h : ∀ c ∈ cs, c < b) (k : Nat)
    (hk : k < cs.length) : packB b cs / b ^ k % b = cs[k] := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    have hc := h c (by simp)
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    cases k with
    | zero =>
      simp only [packB, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    | succ k =>
      simp only [packB, List.getElem_cons_succ]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have e : (c + b * packB b cs) / b = packB b cs := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hc, Nat.zero_add]
      rw [e]
      exact ih (fun x hx => h x (by simp [hx])) k (by simpa using hk)

theorem packB_divs (b x m : Nat) (ds : List Nat) (hb : 0 < b) (hm : 0 < m)
    (hd : ∀ k (h : k < ds.length), ds[k] = m * b ^ k) :
    packB b (ds.map fun d => x / d % b) = x / m % b ^ ds.length := by
  induction ds generalizing m with
  | nil => simp [packB, Nat.mod_one]
  | cons d ds ih =>
    have h0 : d = m := by
      have := hd 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.pow_zero, Nat.mul_one] using this
    have ih' := ih (m * b) (Nat.mul_pos hm hb) fun k h => by
      have := hd (k + 1) (by simpa using h)
      simp only [List.getElem_cons_succ] at this
      rw [this, Nat.pow_succ', Nat.mul_assoc]
    simp only [List.map_cons, packB, List.length_cons]
    rw [ih', h0, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.mod_mul]

/-! Findings words. -/

theorem code_le (f : Finding) : f.code ≤ 4 := by cases f <;> decide

theorem code_toNat_lt (f : Finding) : f.code.toNat < 8 := by cases f <;> decide

theorem codes_lt (fs : List Finding) : ∀ c ∈ fs.map (fun f => f.code.toNat), c < 8 := by
  intro c hc
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
  exact code_toNat_lt f

theorem findingsWord_toNat (fs : List Finding) (hl : fs.length ≤ 21) :
    (findingsWord fs).toNat = packB 8 (fs.map fun f => f.code.toNat) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons] at hl
    have ih' := ih (by omega)
    have hb := packB_lt 8 _ (codes_lt fs)
    have hp : 8 ^ (fs.map fun f => f.code.toNat).length ≤ 8 ^ 20 :=
      Nat.pow_le_pow_right (by decide) (by simp; omega)
    have hf := code_toNat_lt f
    simp only [findingsWord, List.foldr_cons, List.map_cons, packB] at ih' ⊢
    rw [UInt64.toNat_add, UInt64.toNat_mul, ih']
    simp only [UInt64.reduceToNat, Nat.reducePow] at hp ⊢
    omega

theorem word_lt (fs : List Finding) (hl : fs.length ≤ 21) :
    (findingsWord fs).toNat < 8 ^ fs.length := by
  rw [findingsWord_toNat fs hl]
  simpa using packB_lt 8 _ (codes_lt fs)

/-- Finding `k` of a findings word, with the divisor `d` equal to `8 ^ k`. -/
theorem digit (fs : List Finding) (hl : fs.length ≤ 21) (k : Nat) (hk : k < fs.length)
    (d : UInt64) (hd : d.toNat = 8 ^ k) : findingsWord fs / d % 8 = fs[k].code := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_div, findingsWord_toNat fs hl, hd,
    show (8 : UInt64).toNat = 8 from rfl, packB_div 8 _ (codes_lt fs) k (by simpa using hk)]
  simp

theorem digit0 (fs : List Finding) (hl : fs.length ≤ 21) (hk : 0 < fs.length) :
    findingsWord fs % (8 : UInt64) = fs[0].code := by
  have h := digit fs hl 0 hk 1 rfl
  rwa [UInt64.div_one] at h

theorem word_append_na (fs : List Finding) : findingsWord (fs ++ [.na]) = findingsWord fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, findingsWord, List.foldr_cons] at ih ⊢
    rw [ih]

theorem join_na (a : Finding) : a.join .na = a := by cases a <;> rfl

theorem na_join (a : Finding) : Finding.na.join a = a := by cases a <;> rfl

theorem join_assoc (a b c : Finding) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem verdictOf_append (as bs : List Finding) :
    verdictOf (as ++ bs) = (verdictOf as).join (verdictOf bs) := by
  induction as with
  | nil => simp [verdictOf, na_join]
  | cons a as ih =>
    simp only [verdictOf, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, join_assoc]

theorem verdict_append_na (fs : List Finding) : verdictOf (fs ++ [.na]) = verdictOf fs := by
  rw [verdictOf_append]
  exact join_na _

/-! Malformed masks. -/

theorem bad_le (w l : UInt64) : (bad w l).toNat ≤ 1 := by
  unfold bad
  split <;> decide

theorem maskOf_toNat (ws : List (UInt64 × UInt64)) (hl : ws.length ≤ 64) :
    (maskOf ws).toNat = packB 2 (ws.map fun p => (bad p.1 p.2).toNat) := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    simp only [List.length_cons] at hl
    have ih' := ih (by omega)
    have hb := packB_lt 2 (ws.map fun p => (bad p.1 p.2).toNat) (by
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      have := bad_le q.1 q.2
      omega)
    have hp : 2 ^ (ws.map fun p => (bad p.1 p.2).toNat).length ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by decide) (by simp; omega)
    have hf := bad_le p.1 p.2
    simp only [maskOf, List.foldr_cons, List.map_cons, packB] at ih' ⊢
    rw [UInt64.toNat_add, UInt64.toNat_mul, ih']
    simp only [UInt64.reduceToNat, Nat.reducePow] at hp ⊢
    omega

/-- Bit `k` of the mask is set exactly when word `k` is above its largest valid value. -/
theorem mask_bit (ws : List (UInt64 × UInt64)) (hl : ws.length ≤ 64) (k : Nat)
    (hk : k < ws.length) : (maskOf ws).toNat / 2 ^ k % 2 = 1 ↔ ws[k].2 < ws[k].1 := by
  rw [maskOf_toNat ws hl, packB_div 2 _ (by
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      have := bad_le q.1 q.2
      omega) k (by simpa using hk)]
  simp only [List.getElem_map, bad]
  split <;> simp_all

theorem maskOf_eq_zero (ws : List (UInt64 × UInt64)) (hl : ws.length ≤ 64) :
    maskOf ws = 0 ↔ ∀ p ∈ ws, p.1 ≤ p.2 := by
  induction ws with
  | nil => simp [maskOf]
  | cons p ws ih =>
    simp only [List.length_cons] at hl
    have hm := maskOf_toNat ws (by omega)
    have hb := packB_lt 2 (ws.map fun p => (bad p.1 p.2).toNat) (by
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      have := bad_le q.1 q.2
      omega)
    have hp : 2 ^ (ws.map fun p => (bad p.1 p.2).toNat).length ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by decide) (by simp; omega)
    rw [List.forall_mem_cons, ← ih (by omega)]
    have e : maskOf (p :: ws) = bad p.1 p.2 + 2 * maskOf ws := rfl
    have hz : bad p.1 p.2 = 0 ↔ p.1 ≤ p.2 := by
      unfold bad
      split
      · rename_i h
        exact ⟨fun e => absurd e (by decide), fun e => absurd h (UInt64.not_lt.mpr e)⟩
      · rename_i h
        exact ⟨fun _ => UInt64.not_lt.mp h, fun _ => rfl⟩
    have hf := bad_le p.1 p.2
    rw [← hz, e]
    simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, hm, UInt64.reduceToNat]
    simp only [Nat.reducePow] at hp ⊢
    omega

theorem maskOf_get {ws : List (UInt64 × UInt64)} (h : maskOf ws = 0) (k : Nat)
    (hk : k < ws.length := by simp) (hl : ws.length ≤ 64 := by simp) : ws[k].1 ≤ ws[k].2 :=
  (maskOf_eq_zero ws hl).mp h _ (List.getElem_mem hk)

/-! Decoding words. -/

theorem below {n : Nat} {P : UInt64 → Prop} (all : ∀ m, m < n → P (UInt64.ofNat m))
    {w : UInt64} (h : w.toNat < n) : P w := by
  have e := all w.toNat h
  rwa [UInt64.ofNat_toNat] at e

theorem toNat_lt {w b : UInt64} (h : w ≤ b) : w.toNat < b.toNat + 1 :=
  Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp h)

def evOf (w : UInt64) : Ev := if w == 0 then .missing else if w == 1 then .yes else .no

theorem evOf_code {w : UInt64} (h : w ≤ 2) : (evOf w).code = w :=
  below (P := fun w => (evOf w).code = w) (n := 3) (by decide +kernel) (toNat_lt h)

def airspaceOf (w : UInt64) : Airspace :=
  if w == 0 then .missing else if w == 1 then .classB else if w == 2 then .classC
  else if w == 3 then .trsa else .other

theorem airspaceOf_code {w : UInt64} (h : w ≤ 4) : (airspaceOf w).code = w :=
  below (P := fun w => (airspaceOf w).code = w) (n := 5) (by decide +kernel) (toNat_lt h)

def maneuverOf (w : UInt64) : Maneuver :=
  if w == 0 then .missing else if w == 1 then .straightIn else if w == 2 then .turningBase
  else if w == 3 then .willTurnBase else .other

theorem maneuverOf_code {w : UInt64} (h : w ≤ 4) : (maneuverOf w).code = w :=
  below (P := fun w => (maneuverOf w).code = w) (n := 5) (by decide +kernel) (toNat_lt h)

def serviceOf (w : UInt64) : Service :=
  if w == 0 then .missing else if w == 1 then .basic else if w == 2 then .trsa
  else if w == 3 then .classC else if w == 4 then .classB else .none

theorem serviceOf_code {w : UInt64} (h : w ≤ 5) : (serviceOf w).code = w :=
  below (P := fun w => (serviceOf w).code = w) (n := 6) (by decide +kernel) (toNat_lt h)

def separationOf (w : UInt64) : Separation :=
  if w == 0 then .missing else if w == 1 then .visual else if w == 2 then .vertical else .target

theorem separationOf_code {w : UInt64} (h : w ≤ 3) : (separationOf w).code = w :=
  below (P := fun w => (separationOf w).code = w) (n := 4) (by decide +kernel) (toNat_lt h)

def findingOf (w : UInt64) : Finding :=
  if w == 0 then .na else if w == 1 then .met else if w == 2 then .failed
  else if w == 3 then .incomplete else .outside

theorem findingOf_code {w : UInt64} (h : w ≤ 4) : (findingOf w).code = w :=
  below (P := fun w => (findingOf w).code = w) (n := 5) (by decide +kernel) (toNat_lt h)

def pathsOf (w : UInt64) : Paths := ⟨w % 2 == 1, w / 2 % 2 == 1⟩

theorem pathsOf_code {w : UInt64} (h : w ≤ 3) : (pathsOf w).code = w :=
  below (P := fun w => (pathsOf w).code = w) (n := 4) (by decide +kernel) (toNat_lt h)

/-! The exchange. -/

def exchangeOf (s : UInt64) : Exchange := ⟨(s % 8).toNat, (s / 8).toNat⟩

/-- The valid state words are the codes of the reachable states. -/
theorem state_iff (s : UInt64) :
    (s < 24 && s % 8 ≤ 4) = true ↔ ∃ x : Exchange, x.Canonical ∧ x.code = s := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have := below (P := fun s => s % 8 ≤ 4 →
        ((exchangeOf s).controller ≤ 4 ∧ (exchangeOf s).pilot ≤ 2) ∧ (exchangeOf s).code = s)
      (n := 24) (by decide +kernel) (UInt64.lt_iff_toNat_lt.mp h1) h2
    exact ⟨_, this⟩
  · rintro ⟨⟨c, p⟩, hx, rfl⟩
    obtain ⟨hc, hp⟩ : c ≤ 4 ∧ p ≤ 2 := hx
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases ‹c = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
      rcases ‹p = 0 ∨ _› with rfl | rfl | rfl <;> decide

def eventOf (w : UInt64) : Event :=
  if w % 16 == 1 then
    .traffic (w / 16 % 2 == 1) (w / 32 % 2 == 1) (w / 64 % 2 == 1) (w / 128 % 2 == 1)
  else if w % 16 == 2 then .sight
  else if w % 16 == 3 then .instruct
  else if w % 16 == 4 then .ack (w / 16 % 2 == 1) (w / 32 % 2 == 1)
  else if w % 16 == 5 then .statement (w / 16 % 2 == 1) (w / 32 % 2 == 1)
  else .approve

theorem eventOk_lt {w : UInt64} (h : eventOk w = true) : w.toNat < 256 := by
  have key : ∀ k : UInt64, k.toNat ≤ 16 → w / 16 < k → w.toNat < 256 := by
    intro k hk hw
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, show (16 : UInt64).toNat = 16 from rfl] at hw
    omega
  unfold eventOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
  · exact key 16 (by decide) h
  · exact key 4 (by decide) h
  · exact key 1 (by decide) (by rw [beq_iff_eq.mp h]; decide)

theorem event_iff (w : UInt64) : eventOk w = true ↔ ∃ e : Event, e.code = w := by
  constructor
  · intro h
    exact ⟨_, below (P := fun w => eventOk w = true → (eventOf w).code = w) (n := 256)
      (by decide +kernel) (eventOk_lt h) h⟩
  · rintro ⟨e, rfl⟩
    cases e with
    | traffic p d t i => cases p <;> cases d <;> cases t <;> cases i <;> decide
    | ack a c => cases a <;> cases c <;> decide
    | statement s u => cases s <;> cases u <;> decide
    | _ => decide

theorem exchange_row (x : Exchange) (hx : x.Canonical) (e : Event) : x.call e = x.results e := by
  rcases x with ⟨c, p⟩
  obtain ⟨hc, hp⟩ : c ≤ 4 ∧ p ≤ 2 := hx
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases ‹c = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
    rcases ‹p = 0 ∨ _› with rfl | rfl | rfl <;>
    cases e with
    | traffic p d t i => cases p <;> cases d <;> cases t <;> cases i <;> decide +kernel
    | ack a c => cases a <;> cases c <;> decide +kernel
    | statement s u => cases s <;> cases u <;> decide +kernel
    | _ => decide +kernel

theorem exchange_malformed {state event : UInt64}
    (h : ¬ ∃ (x : Exchange) (e : Event), x.Canonical ∧ x.code = state ∧ e.code = event) :
    exchange state event = (0, 7, (if (state < 24 && state % 8 ≤ 4) = true then 0 else 1) +
      2 * (if eventOk event = true then 0 else 1)) := by
  unfold exchange
  extract_lets m
  split
  · rename_i hz
    have hs : (state < 24 && state % 8 ≤ 4) = true := by
      cases h1 : (state < 24 && state % 8 ≤ 4) <;> cases h2 : eventOk event <;>
        simp_all [m] <;> exact absurd hz (by decide)
    have he : eventOk event = true := by
      cases h1 : (state < 24 && state % 8 ≤ 4) <;> cases h2 : eventOk event <;>
        simp_all [m] <;> exact absurd hz (by decide)
    obtain ⟨x, hx, ex⟩ := (state_iff state).mp hs
    obtain ⟨e, ee⟩ := (event_iff event).mp he
    exact absurd ⟨x, e, hx, ex, ee⟩ h
  · rfl

/-! The joint condition. -/

def commonDivs : List UInt64 :=
  [1, 8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824, 8589934592]

def towerDivs : List UInt64 := [1, 8, 64, 512, 4096, 32768, 262144, 2097152]

def pilotDivs : List UInt64 := [1, 8, 64, 512, 4096, 32768, 262144]

def digitsOf (w : UInt64) (ds : List UInt64) : List Finding := ds.map fun d => findingOf (w / d % 8)

theorem digitsOf_word (w : UInt64) (ds : List UInt64) (hl : ds.length ≤ 21)
    (hd : ∀ k (h : k < ds.length), ds[k].toNat = 8 ^ k) (hw : w.toNat < 8 ^ ds.length)
    (hv : ∀ d ∈ ds, w / d % 8 ≤ 4) : findingsWord (digitsOf w ds) = w := by
  apply UInt64.toNat_inj.mp
  rw [findingsWord_toNat _ (by simpa [digitsOf] using hl)]
  have e : (digitsOf w ds).map (fun f => f.code.toNat) =
      (ds.map UInt64.toNat).map fun d => w.toNat / d % 8 := by
    simp only [digitsOf, List.map_map]
    apply List.map_congr_left
    intro d hd'
    simp only [Function.comp_apply]
    rw [findingOf_code (hv d hd')]
    simp [UInt64.toNat_mod, UInt64.toNat_div]
  rw [e, packB_divs 8 w.toNat 1 _ (by decide) (by decide)
    (fun k h => by simpa using hd k (by simpa using h)), Nat.div_one,
    Nat.mod_eq_of_lt (by simpa using hw)]

/-- The findings that a position of a call's findings word can hold: those of `need`, those of
`need` of a comparison, and those of a gate. -/
inductive Digit where
  | need
  | bool
  | gate

def Digit.ok : Digit → Finding → Bool
  | .need, f => f == .met || f == .failed || f == .incomplete
  | .bool, f => f == .met || f == .failed
  | .gate, f => f != .outside

/-- Each finding of a list holds what its position can hold. -/
def shapeOk : List Digit → List Finding → Bool
  | [], [] => true
  | k :: ks, f :: fs => k.ok f && shapeOk ks fs
  | _, _ => false

def visualShape : List Digit :=
  [.bool, .need, .need, .need, .need, .need, .need, .need, .need, .need, .need, .need]

def towerShape : List Digit := [.need, .need, .need, .need, .need, .gate, .need, .gate]

def pilotShape : List Digit := [.need, .need, .bool, .gate, .gate, .gate, .gate]

theorem needDigit_code (f : Finding) : needDigit f.code = Digit.need.ok f := by cases f <;> rfl

theorem boolDigit_code (f : Finding) : boolDigit f.code = Digit.bool.ok f := by cases f <;> rfl

theorem gateDigit_code (f : Finding) : gateDigit f.code = Digit.gate.ok f := by cases f <;> rfl

theorem common_word (fs : List Finding) (hl : fs.length = 12) :
    commonOk (findingsWord fs) = shapeOk visualShape fs ∧
      commonVerdict (findingsWord fs) = (verdictOf fs).code := by
  have hw : findingsWord fs < 68719476736 := by
    have := word_lt fs (by omega)
    rw [hl] at this
    exact UInt64.lt_iff_toNat_lt.mpr this
  have e0 := digit0 fs (by omega) (by omega)
  have e1 := digit fs (by omega) 1 (by omega) 8 (by decide)
  have e2 := digit fs (by omega) 2 (by omega) 64 (by decide)
  have e3 := digit fs (by omega) 3 (by omega) 512 (by decide)
  have e4 := digit fs (by omega) 4 (by omega) 4096 (by decide)
  have e5 := digit fs (by omega) 5 (by omega) 32768 (by decide)
  have e6 := digit fs (by omega) 6 (by omega) 262144 (by decide)
  have e7 := digit fs (by omega) 7 (by omega) 2097152 (by decide)
  have e8 := digit fs (by omega) 8 (by omega) 16777216 (by decide)
  have e9 := digit fs (by omega) 9 (by omega) 134217728 (by decide)
  have e10 := digit fs (by omega) 10 (by omega) 1073741824 (by decide)
  have e11 := digit fs (by omega) 11 (by omega) 8589934592 (by decide)
  simp only [commonOk, commonVerdict, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      needDigit_code, boolDigit_code, hw,
    decide_true, Bool.true_and, join_code, join_zero]
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, fs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, verdictOf, List.foldr_cons,
    List.foldr_nil, shapeOk, visualShape, Bool.and_true, Bool.and_assoc, and_self]

theorem methodVerdict_word (fs : List Finding) (hl : fs.length = 8) :
    methodVerdict (findingsWord fs) = (verdictOf fs).code := by
  have e0 := digit0 fs (by omega) (by omega)
  have e1 := digit fs (by omega) 1 (by omega) 8 (by decide)
  have e2 := digit fs (by omega) 2 (by omega) 64 (by decide)
  have e3 := digit fs (by omega) 3 (by omega) 512 (by decide)
  have e4 := digit fs (by omega) 4 (by omega) 4096 (by decide)
  have e5 := digit fs (by omega) 5 (by omega) 32768 (by decide)
  have e6 := digit fs (by omega) 6 (by omega) 262144 (by decide)
  have e7 := digit fs (by omega) 7 (by omega) 2097152 (by decide)
  simp only [methodVerdict, e0, e1, e2, e3, e4, e5, e6, e7, join_code, join_zero]
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, _ | ⟨a8, fs⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, verdictOf, List.foldr_cons,
    List.foldr_nil]

theorem tower_word (fs : List Finding) (hl : fs.length = 8) :
    towerOk (findingsWord fs) = shapeOk towerShape fs := by
  have hw : findingsWord fs < 16777216 := by
    have := word_lt fs (by omega)
    rw [hl] at this
    exact UInt64.lt_iff_toNat_lt.mpr this
  have e0 := digit0 fs (by omega) (by omega)
  have e1 := digit fs (by omega) 1 (by omega) 8 (by decide)
  have e2 := digit fs (by omega) 2 (by omega) 64 (by decide)
  have e3 := digit fs (by omega) 3 (by omega) 512 (by decide)
  have e4 := digit fs (by omega) 4 (by omega) 4096 (by decide)
  have e5 := digit fs (by omega) 5 (by omega) 32768 (by decide)
  have e6 := digit fs (by omega) 6 (by omega) 262144 (by decide)
  have e7 := digit fs (by omega) 7 (by omega) 2097152 (by decide)
  simp only [towerOk, e0, e1, e2, e3, e4, e5, e6, e7, needDigit_code, gateDigit_code, hw,
      decide_true,
    Bool.true_and]
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, _ | ⟨a8, fs⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, shapeOk, towerShape, Bool.and_true,
    Bool.and_assoc]

theorem pilot_word (fs : List Finding) (hl : fs.length = 7) :
    pilotOk (findingsWord fs) = shapeOk pilotShape fs ∧
      methodVerdict (findingsWord fs) = (verdictOf fs).code := by
  have hv := methodVerdict_word (fs ++ [Finding.na]) (by simp [hl])
  rw [word_append_na, verdict_append_na] at hv
  refine ⟨?_, hv⟩
  have hw : findingsWord fs < 2097152 := by
    have := word_lt fs (by omega)
    rw [hl] at this
    exact UInt64.lt_iff_toNat_lt.mpr this
  have e0 := digit0 fs (by omega) (by omega)
  have e1 := digit fs (by omega) 1 (by omega) 8 (by decide)
  have e2 := digit fs (by omega) 2 (by omega) 64 (by decide)
  have e3 := digit fs (by omega) 3 (by omega) 512 (by decide)
  have e4 := digit fs (by omega) 4 (by omega) 4096 (by decide)
  have e5 := digit fs (by omega) 5 (by omega) 32768 (by decide)
  have e6 := digit fs (by omega) 6 (by omega) 262144 (by decide)
  simp only [pilotOk, e0, e1, e2, e3, e4, e5, e6, needDigit_code, boolDigit_code, gateDigit_code,
      hw,
    decide_true, Bool.true_and]
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, fs⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, shapeOk, pilotShape, Bool.and_true,
    Bool.and_assoc]

/-! The findings of every row have their positions' shapes, and every list of that shape is a
row's findings. -/

theorem need_ok (e : Ev) : Digit.need.ok e.need = true := by cases e <;> rfl

theorem bool_ok (b : Bool) : Digit.bool.ok (Ev.ofBool b).need = true := by cases b <;> rfl

theorem gate_need_ok (a e : Ev) : Digit.gate.ok (a.gate e.need) = true := by
  cases a <;> cases e <;> rfl

theorem visual_shape (v : Visual) : shapeOk visualShape v.findings = true := by
  simp only [Visual.findings, shapeOk, visualShape, need_ok, bool_ok, Bool.and_self]

theorem tower_shape (t : Tower) : shapeOk towerShape t.findings = true := by
  simp only [Tower.findings, shapeOk, towerShape, need_ok, gate_need_ok, Bool.and_self]

theorem pilot_shape (p : Pilot) : shapeOk pilotShape p.findings = true := by
  simp only [Pilot.findings, shapeOk, pilotShape, need_ok, bool_ok, gate_need_ok, Bool.and_self]

/-- Evidence whose `need` is a given finding of `need`. -/
def evOfNeed : Finding → Ev
  | .met => .yes
  | .failed => .no
  | _ => .missing

/-- A gate's evidence and requirement whose gate is a given finding of a gate. -/
def gateOf : Finding → Ev × Ev
  | .na => (.no, .missing)
  | .met => (.yes, .yes)
  | .failed => (.yes, .no)
  | _ => (.missing, .missing)

theorem need_evOfNeed (f : Finding) (h : Digit.need.ok f = true) : (evOfNeed f).need = f := by
  cases f <;> simp_all [Digit.ok] <;> rfl

theorem gate_gateOf (f : Finding) (h : Digit.gate.ok f = true) :
    (gateOf f).1.gate (gateOf f).2.need = f := by
  cases f <;> simp_all [Digit.ok] <;> rfl

theorem not_not_ev (e : Ev) : e.not.not = e := by cases e <;> rfl

/-- A `Visual` row whose findings are `fs`, for a list of the visual shape. -/
def visualOf (fs : List Finding) : Visual :=
  let f := fun k => fs.getD k .na
  ⟨if f 0 == .met then 0 else 180, 0, evOfNeed (f 1), evOfNeed (f 2), evOfNeed (f 3),
    evOfNeed (f 4), evOfNeed (f 5), evOfNeed (f 6), evOfNeed (f 7), evOfNeed (f 8),
    evOfNeed (f 9), (evOfNeed (f 10)).not,
    if f 11 == .met then .other else if f 11 == .failed then .classB else .missing,
    if f 11 == .met then .no else .yes, if f 11 == .met then .no else .yes, .no, .no⟩

def towerOf (fs : List Finding) : Tower :=
  let f := fun k => fs.getD k .na
  ⟨evOfNeed (f 0), evOfNeed (f 1), evOfNeed (f 2), evOfNeed (f 3), evOfNeed (f 4),
    (gateOf (f 5)).1, (gateOf (f 5)).2, (evOfNeed (f 6)).not, (gateOf (f 7)).1,
    (gateOf (f 7)).2⟩

def pilotOf (fs : List Finding) : Pilot :=
  let f := fun k => fs.getD k .na
  ⟨evOfNeed (f 0), evOfNeed (f 1), ⟨f 2 == .met, false⟩, (gateOf (f 3)).1, (gateOf (f 3)).2,
    (gateOf (f 4)).1, (gateOf (f 4)).2, (gateOf (f 5)).1, 0, (gateOf (f 5)).2,
    (gateOf (f 6)).1, if f 6 == .met then 500 else 0⟩

theorem visualOf_findings (fs : List Finding) (h : shapeOk visualShape fs = true) :
    (visualOf fs).findings = fs := by
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, fs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [shapeOk, visualShape] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [visualOf, Visual.findings, List.getD_cons_zero, List.getD_cons_succ, Visual.excluded,
    not_not_ev, need_evOfNeed _ h1, need_evOfNeed _ h2, need_evOfNeed _ h3, need_evOfNeed _ h4,
    need_evOfNeed _ h5, need_evOfNeed _ h6, need_evOfNeed _ h7, need_evOfNeed _ h8,
    need_evOfNeed _ h9, need_evOfNeed _ h10]
  cases a0 <;> cases a11 <;> simp_all [Digit.ok] <;> decide

theorem towerOf_findings (fs : List Finding) (h : shapeOk towerShape fs = true) :
    (towerOf fs).findings = fs := by
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, _ | ⟨a8, fs⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [shapeOk, towerShape] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [towerOf, Tower.findings, List.getD_cons_zero, List.getD_cons_succ, not_not_ev,
    need_evOfNeed _ h0, need_evOfNeed _ h1, need_evOfNeed _ h2, need_evOfNeed _ h3,
    need_evOfNeed _ h4, need_evOfNeed _ h6, gate_gateOf _ h5, gate_gateOf _ h7]

theorem pilotOf_findings (fs : List Finding) (h : shapeOk pilotShape fs = true) :
    (pilotOf fs).findings = fs := by
  rcases fs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ |
      ⟨a6, _ | ⟨a7, fs⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [shapeOk, pilotShape] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [pilotOf, Pilot.findings, List.getD_cons_zero, List.getD_cons_succ,
    need_evOfNeed _ h0, need_evOfNeed _ h1, gate_gateOf _ h3, gate_gateOf _ h4]
  cases a2 <;> cases a5 <;> cases a6 <;> simp_all [Digit.ok] <;> decide

/-! Words of shaped findings. -/

theorem findingOf_le {w : UInt64} (h : findingOf w ≠ .outside) : w ≤ 4 := by
  unfold findingOf at h
  split at h
  · rename_i e; rw [beq_iff_eq.mp e]; decide
  · split at h
    · rename_i e; rw [beq_iff_eq.mp e]; decide
    · split at h
      · rename_i e; rw [beq_iff_eq.mp e]; decide
      · split at h
        · rename_i e; rw [beq_iff_eq.mp e]; decide
        · exact absurd rfl h

/-- The program's check of a digit for a position of shape `k`. -/
def Digit.word : Digit → UInt64 → Bool
  | .need, d => needDigit d
  | .bool, d => boolDigit d
  | .gate, d => gateDigit d

theorem ok_findingOf (k : Digit) (w : UInt64) : k.ok (findingOf w) = k.word w := by
  by_cases h : w ≤ 4
  · exact below (P := fun w => k.ok (findingOf w) = k.word w) (n := 5)
      (by cases k <;> decide +kernel) (toNat_lt h)
  · have hw : findingOf w = .outside := Decidable.byContradiction fun e => h (findingOf_le e)
    have h3 : ¬ w ≤ 3 := fun e => h (UInt64.le_trans e (by decide))
    rw [hw, show k.ok .outside = false by cases k <;> rfl]
    have h1 : w ≠ 1 := by rintro rfl; exact h (by decide)
    have h2 : w ≠ 2 := by rintro rfl; exact h (by decide)
    cases k <;> simp [Digit.word, needDigit, boolDigit, gateDigit, h1, h2, h3]

theorem shape_le (ks : List Digit) (w : UInt64) (ds : List UInt64)
    (h : shapeOk ks (digitsOf w ds) = true) : ∀ d ∈ ds, w / d % 8 ≤ 4 := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => simp [digitsOf, shapeOk] at h
    | cons k ks =>
      simp only [digitsOf, List.map_cons, shapeOk, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · apply findingOf_le
        intro e
        rw [e] at h
        cases k <;> simp [Digit.ok] at h
      · exact ih ks h.2 x hx

/-- The valid common words are the findings words of `Visual` rows. -/
theorem commonOk_iff (w : UInt64) :
    commonOk w = true ↔ ∃ v : Visual, findingsWord v.findings = w := by
  constructor
  · intro h
    have hs : shapeOk visualShape (digitsOf w commonDivs) = true := by
      simp only [commonOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [shapeOk, visualShape, digitsOf, commonDivs, ok_findingOf, Digit.word, UInt64.div_one, h]
    refine ⟨visualOf (digitsOf w commonDivs), ?_⟩
    rw [visualOf_findings _ hs]
    refine digitsOf_word w commonDivs (by decide) (by decide) ?_ (shape_le _ _ _ hs)
    simp only [commonOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.lt_iff_toNat_lt.mp h.1.1.1.1.1.1.1.1.1.1.1.1
  · rintro ⟨v, rfl⟩
    rw [(common_word v.findings rfl).1, visual_shape]

theorem towerOk_iff (w : UInt64) :
    towerOk w = true ↔ ∃ t : Tower, findingsWord t.findings = w := by
  constructor
  · intro h
    have hs : shapeOk towerShape (digitsOf w towerDivs) = true := by
      simp only [towerOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [shapeOk, towerShape, digitsOf, towerDivs, ok_findingOf, Digit.word, UInt64.div_one, h]
    refine ⟨towerOf (digitsOf w towerDivs), ?_⟩
    rw [towerOf_findings _ hs]
    refine digitsOf_word w towerDivs (by decide) (by decide) ?_ (shape_le _ _ _ hs)
    simp only [towerOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.lt_iff_toNat_lt.mp h.1.1.1.1.1.1.1.1
  · rintro ⟨t, rfl⟩
    rw [tower_word t.findings rfl, tower_shape]

theorem pilotOk_iff (w : UInt64) :
    pilotOk w = true ↔ ∃ p : Pilot, findingsWord p.findings = w := by
  constructor
  · intro h
    have hs : shapeOk pilotShape (digitsOf w pilotDivs) = true := by
      simp only [pilotOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [shapeOk, pilotShape, digitsOf, pilotDivs, ok_findingOf, Digit.word, UInt64.div_one, h]
    refine ⟨pilotOf (digitsOf w pilotDivs), ?_⟩
    rw [pilotOf_findings _ hs]
    refine digitsOf_word w pilotDivs (by decide) (by decide) ?_ (shape_le _ _ _ hs)
    simp only [pilotOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.lt_iff_toNat_lt.mp h.1.1.1.1.1.1.1
  · rintro ⟨p, rfl⟩
    rw [(pilot_word p.findings rfl).1, pilot_shape]

theorem joint_row (j : Joint) (hj : j.Canonical) : j.call = j.results := by
  rcases j with ⟨common, method, fs⟩
  obtain ⟨⟨v, rfl⟩, h⟩ := hj
  obtain ⟨c1, c2⟩ := common_word v.findings rfl
  rw [visual_shape] at c1
  rcases h with ⟨rfl, t, rfl⟩ | ⟨rfl, p, rfl⟩
  · have m1 : methodOk (findingsWord t.findings) 1 = true := by
      simp [methodOk, tower_word t.findings rfl, tower_shape]
    have m2 := methodVerdict_word t.findings rfl
    simp only [Joint.call, joint, Joint.results, Joint.verdict, Method.code, c1, c2, m1, m2,
      verdictOf_append, join_zero, join_code, join_na]
    rfl
  · have m1 : methodOk (findingsWord p.findings) 2 = true := by
      simp [methodOk, (pilot_word p.findings rfl).1, pilot_shape]
    have m2 := (pilot_word p.findings rfl).2
    simp only [Joint.call, joint, Joint.results, Joint.verdict, Method.code, c1, c2, m1, m2,
      verdictOf_append, join_zero, join_code, join_na]
    rfl

theorem kind_iff (k : UInt64) : (k == 1 || k == 2) = true ↔ ∃ m : Method, m.code = k := by
  constructor
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact ⟨.tower, rfl⟩
    · exact ⟨.pilot, rfl⟩
  · rintro ⟨m, rfl⟩
    cases m <;> rfl

/-- The valid method words of a method code are the findings words of that method's rows. -/
theorem methodOk_iff (w kind : UInt64) :
    methodOk w kind = true ↔ (kind = 1 ∧ ∃ t : Tower, findingsWord t.findings = w) ∨
      (kind = 2 ∧ ∃ p : Pilot, findingsWord p.findings = w) := by
  rw [← towerOk_iff, ← pilotOk_iff]
  simp only [methodOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem joint_malformed {common method kind : UInt64}
    (h : ¬ ∃ j : Joint, j.Canonical ∧ j.words = [common, method, kind]) :
    joint common method kind = (7, 0, (if commonOk common = true then 0 else 1) +
      2 * ((if methodOk method kind = true then 0 else 1) +
        2 * (if (kind == 1 || kind == 2) = true then 0 else 1))) := by
  unfold joint
  extract_lets m
  split
  · rename_i hz
    have all : commonOk common = true ∧ methodOk method kind = true := by
      cases h1 : commonOk common <;> cases h2 : methodOk method kind <;>
        cases h3 : (kind == 1 || kind == 2) <;> simp_all [m] <;> exact absurd hz (by decide)
    obtain ⟨h1, h2⟩ := all
    obtain ⟨v, rfl⟩ := (commonOk_iff common).mp h1
    rcases (methodOk_iff method kind).mp h2 with ⟨rfl, t, rfl⟩ | ⟨rfl, p, rfl⟩
    · exact absurd ⟨⟨v.findings, .tower, t.findings⟩, ⟨⟨v, rfl⟩, .inl ⟨rfl, t, rfl⟩⟩, rfl⟩ h
    · exact absurd ⟨⟨v.findings, .pilot, p.findings⟩, ⟨⟨v, rfl⟩, .inr ⟨rfl, p, rfl⟩⟩, rfl⟩ h
  · rfl

/-! Malformed words. -/

theorem visual_malformed {fa fb before after perf wake closure routes weather pos sight lsuper air
    rotA crA rotB crB : UInt64}
    (h : ¬ ∃ r : Visual, r.words = [fa, fb, before, after, perf, wake, closure, routes, weather,
      pos, sight, lsuper, air, rotA, crA, rotB, crB]) :
    visual fa fb before after perf wake closure routes weather pos sight lsuper air rotA crA rotB
      crB = (7, 0, maskOf [(fa, top), (fb, top), (before, 2), (after, 2), (perf, 2), (wake, 2),
      (closure, 2), (routes, 2), (weather, 2), (pos, 2), (sight, 2), (lsuper, 2), (air, 4),
      (rotA, 2), (crA, 2), (rotB, 2), (crB, 2)]) := by
  unfold visual
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m
  split
  · rename_i hz
    have hm : maskOf [(fa, top), (fb, top), (before, 2), (after, 2), (perf, 2), (wake, 2),
        (closure, 2), (routes, 2), (weather, 2), (pos, 2), (sight, 2), (lsuper, 2), (air, 4),
        (rotA, 2), (crA, 2), (rotB, 2), (crB, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨fa, fb, evOf before, evOf after, evOf perf, evOf wake, evOf closure,
        evOf routes, evOf weather, evOf pos, evOf sight, evOf lsuper, airspaceOf air, evOf rotA,
        evOf crA, evOf rotB, evOf crB⟩, ?_⟩ h
    simp only [Visual.words, evOf_code (w := before) (maskOf_get hm 2),
        evOf_code (w := after) (maskOf_get hm 3), evOf_code (w := perf) (maskOf_get hm 4),
        evOf_code (w := wake) (maskOf_get hm 5), evOf_code (w := closure) (maskOf_get hm 6),
        evOf_code (w := routes) (maskOf_get hm 7), evOf_code (w := weather) (maskOf_get hm 8),
        evOf_code (w := pos) (maskOf_get hm 9), evOf_code (w := sight) (maskOf_get hm 10),
        evOf_code (w := lsuper) (maskOf_get hm 11), airspaceOf_code (w := air) (maskOf_get hm 12),
        evOf_code (w := rotA) (maskOf_get hm 13), evOf_code (w := crA) (maskOf_get hm 14),
        evOf_code (w := rotB) (maskOf_get hm 15), evOf_code (w := crB) (maskOf_get hm 16)]
  · rfl

theorem tower_malformed {comm sees adv app instr succ feas wakeReq adj auth : UInt64}
    (h : ¬ ∃ r : Tower, r.words = [comm, sees, adv, app, instr, succ, feas, wakeReq, adj, auth]) :
    tower comm sees adv app instr succ feas wakeReq adj auth = (7, 0, maskOf [(comm, 2), (sees, 2),
      (adv, 2), (app, 2), (instr, 2), (succ, 2), (feas, 2), (wakeReq, 2), (adj, 2), (auth, 2)]) :=
      by
  unfold tower
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m
  split
  · rename_i hz
    have hm : maskOf [(comm, 2), (sees, 2), (adv, 2), (app, 2), (instr, 2), (succ, 2), (feas, 2),
        (wakeReq, 2), (adj, 2), (auth, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf comm, evOf sees, evOf adv, evOf app, evOf instr, evOf succ, evOf feas,
        evOf wakeReq, evOf adj, evOf auth⟩, ?_⟩ h
    simp only [Tower.words, evOf_code (w := comm) (maskOf_get hm 0),
        evOf_code (w := sees) (maskOf_get hm 1), evOf_code (w := adv) (maskOf_get hm 2),
        evOf_code (w := app) (maskOf_get hm 3), evOf_code (w := instr) (maskOf_get hm 4),
        evOf_code (w := succ) (maskOf_get hm 5), evOf_code (w := feas) (maskOf_get hm 6),
        evOf_code (w := wakeReq) (maskOf_get hm 7), evOf_code (w := adj) (maskOf_get hm 8),
        evOf_code (w := auth) (maskOf_get hm 9)]
  · rfl

theorem pilot_malformed {comm reach exch conv inf trans coord mexp proj instr merged obs : UInt64}
    (h : ¬ ∃ r : Pilot, r.words = [comm, reach, exch, conv, inf, trans, coord, mexp, proj, instr,
      merged, obs]) :
    pilot comm reach exch conv inf trans coord mexp proj instr merged obs = (7, 0, maskOf
      [(comm, 2), (reach, 2), (exch, 3), (conv, 2), (inf, 2), (trans, 2), (coord, 2), (mexp, 2),
      (proj, top), (instr, 2), (merged, 2), (obs, top)]) := by
  unfold pilot
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m
  split
  · rename_i hz
    have hm : maskOf [(comm, 2), (reach, 2), (exch, 3), (conv, 2), (inf, 2), (trans, 2), (coord, 2),
        (mexp, 2), (proj, top), (instr, 2), (merged, 2), (obs, top)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf comm, evOf reach, pathsOf exch, evOf conv, evOf inf, evOf trans,
        evOf coord, evOf mexp, proj, evOf instr, evOf merged, obs⟩, ?_⟩ h
    simp only [Pilot.words, evOf_code (w := comm) (maskOf_get hm 0),
        evOf_code (w := reach) (maskOf_get hm 1), pathsOf_code (w := exch) (maskOf_get hm 2),
        evOf_code (w := conv) (maskOf_get hm 3), evOf_code (w := inf) (maskOf_get hm 4),
        evOf_code (w := trans) (maskOf_get hm 5), evOf_code (w := coord) (maskOf_get hm 6),
        evOf_code (w := mexp) (maskOf_get hm 7), evOf_code (w := instr) (maskOf_get hm 9),
        evOf_code (w := merged) (maskOf_get hm 10)]
  · rfl

theorem wake_malformed {req prov : UInt64}
    (h : ¬ ∃ r : Wake, r.words = [req, prov]) :
    wake req prov = (7, 0, maskOf [(req, 2), (prov, 2)]) := by
  unfold wake
  extract_lets m0 m1 m
  split
  · rename_i hz
    have hm : maskOf [(req, 2), (prov, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf req, evOf prov⟩, ?_⟩ h
    simp only [Wake.words, evOf_code (w := req) (maskOf_get hm 0),
        evOf_code (w := prov) (maskOf_get hm 1)]
  · rfl

theorem advisory_malformed {classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA
    freqB classA : UInt64}
    (h : ¬ ∃ r : Advisory, r.words = [classD, sep, onA, onB, manA, manB, opp, omitA, omitB, issA,
      issB, judA, judB, freqA, freqB, classA]) :
    advisory classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA freqB classA =
      (7, 0, maskOf [(classD, 2), (sep, top), (onA, 2), (onB, 2), (manA, 4), (manB, 4), (opp, 2),
      (omitA, 2), (omitB, 2), (issA, 2), (issB, 2), (judA, 2), (judB, 2), (freqA, 2), (freqB, 2),
      (classA, 2)]) := by
  unfold advisory
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m
  split
  · rename_i hz
    have hm : maskOf [(classD, 2), (sep, top), (onA, 2), (onB, 2), (manA, 4), (manB, 4), (opp, 2),
        (omitA, 2), (omitB, 2), (issA, 2), (issB, 2), (judA, 2), (judB, 2), (freqA, 2), (freqB, 2),
        (classA, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf classD, sep, evOf onA, evOf onB, maneuverOf manA, maneuverOf manB,
        evOf opp, evOf omitA, evOf omitB, evOf issA, evOf issB, evOf judA, evOf judB, evOf freqA,
        evOf freqB, evOf classA⟩, ?_⟩ h
    simp only [Advisory.words, evOf_code (w := classD) (maskOf_get hm 0),
        evOf_code (w := onA) (maskOf_get hm 2), evOf_code (w := onB) (maskOf_get hm 3),
        maneuverOf_code (w := manA) (maskOf_get hm 4),
        maneuverOf_code (w := manB) (maskOf_get hm 5), evOf_code (w := opp) (maskOf_get hm 6),
        evOf_code (w := omitA) (maskOf_get hm 7), evOf_code (w := omitB) (maskOf_get hm 8),
        evOf_code (w := issA) (maskOf_get hm 9), evOf_code (w := issB) (maskOf_get hm 10),
        evOf_code (w := judA) (maskOf_get hm 11), evOf_code (w := judB) (maskOf_get hm 12),
        evOf_code (w := freqA) (maskOf_get hm 13), evOf_code (w := freqB) (maskOf_get hm 14),
        evOf_code (w := classA) (maskOf_get hm 15)]
  · rfl

theorem multiple_malformed {infA infB touched visApp estA estB inter sepVis par sep order sepEst
    sight instr : UInt64}
    (h : ¬ ∃ r : Multiple, r.words = [infA, infB, touched, visApp, estA, estB, inter, sepVis, par,
      sep, order, sepEst, sight, instr]) :
    multiple infA infB touched visApp estA estB inter sepVis par sep order sepEst sight instr = (7,
      0, maskOf [(infA, 2), (infB, 2), (touched, 2), (visApp, 2), (estA, 2), (estB, 2), (inter, 2),
      (sepVis, 2), (par, 2), (sep, top), (order, 2), (sepEst, 2), (sight, 2), (instr, 2)]) := by
  unfold multiple
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m
  split
  · rename_i hz
    have hm : maskOf [(infA, 2), (infB, 2), (touched, 2), (visApp, 2), (estA, 2), (estB, 2),
        (inter, 2), (sepVis, 2), (par, 2), (sep, top), (order, 2), (sepEst, 2), (sight, 2),
        (instr, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf infA, evOf infB, evOf touched, evOf visApp, evOf estA, evOf estB,
        evOf inter, evOf sepVis, evOf par, sep, evOf order, evOf sepEst, evOf sight, evOf instr⟩,
        ?_⟩ h
    simp only [Multiple.words, evOf_code (w := infA) (maskOf_get hm 0),
        evOf_code (w := infB) (maskOf_get hm 1), evOf_code (w := touched) (maskOf_get hm 2),
        evOf_code (w := visApp) (maskOf_get hm 3), evOf_code (w := estA) (maskOf_get hm 4),
        evOf_code (w := estB) (maskOf_get hm 5), evOf_code (w := inter) (maskOf_get hm 6),
        evOf_code (w := sepVis) (maskOf_get hm 7), evOf_code (w := par) (maskOf_get hm 8),
        evOf_code (w := order) (maskOf_get hm 10), evOf_code (w := sepEst) (maskOf_get hm 11),
        evOf_code (w := sight) (maskOf_get hm 12), evOf_code (w := instr) (maskOf_get hm 13)]
  · rfl

theorem overtake_malformed {par sep adj ovt tvis inside past wakeReq : UInt64}
    (h : ¬ ∃ r : Overtake, r.words = [par, sep, adj, ovt, tvis, inside, past, wakeReq]) :
    overtake par sep adj ovt tvis inside past wakeReq = (7, 0, maskOf [(par, 2), (sep, top),
      (adj, 2), (ovt, 2), (tvis, 2), (inside, 2), (past, 2), (wakeReq, 2)]) := by
  unfold overtake
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m
  split
  · rename_i hz
    have hm : maskOf [(par, 2), (sep, top), (adj, 2), (ovt, 2), (tvis, 2), (inside, 2), (past, 2),
        (wakeReq, 2)] = 0 := beq_iff_eq.mp hz
    refine absurd ⟨⟨evOf par, sep, evOf adj, evOf ovt, evOf tvis, evOf inside, evOf past,
        evOf wakeReq⟩, ?_⟩ h
    simp only [Overtake.words, evOf_code (w := par) (maskOf_get hm 0),
        evOf_code (w := adj) (maskOf_get hm 2), evOf_code (w := ovt) (maskOf_get hm 3),
        evOf_code (w := tvis) (maskOf_get hm 4), evOf_code (w := inside) (maskOf_get hm 5),
        evOf_code (w := past) (maskOf_get hm 6), evOf_code (w := wakeReq) (maskOf_get hm 7)]
  · rfl

theorem radar_malformed {service method vis vertical isr resolved identified lateral courseA
    patternA courseB patternB vfrRotor otherRotor advDue advIss alertDue alertIss : UInt64}
    (h : ¬ ∃ r : Radar, r.words = [service, method, vis, vertical, isr, resolved, identified,
      lateral, courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue, advIss, alertDue,
      alertIss]) :
    radar service method vis vertical isr resolved identified lateral courseA patternA courseB
      patternB vfrRotor otherRotor advDue advIss alertDue alertIss = (7, 0, maskOf [(service, 5),
      (method, 3), (vis, 4), (vertical, top), (isr, 2), (resolved, 2), (identified, 2),
      (lateral, top), (courseA, 2), (patternA, 2), (courseB, 2), (patternB, 2), (vfrRotor, 2),
      (otherRotor, 2), (advDue, 2), (advIss, 2), (alertDue, 2), (alertIss, 2)]) := by
  unfold radar
  extract_lets m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m
  split
  · rename_i hz
    have hm : maskOf [(service, 5), (method, 3), (vis, 4), (vertical, top), (isr, 2), (resolved, 2),
        (identified, 2), (lateral, top), (courseA, 2), (patternA, 2), (courseB, 2), (patternB, 2),
        (vfrRotor, 2), (otherRotor, 2), (advDue, 2), (advIss, 2), (alertDue, 2), (alertIss, 2)] = 0
        := beq_iff_eq.mp hz
    refine absurd ⟨⟨serviceOf service, separationOf method, findingOf vis, vertical, evOf isr,
        evOf resolved, evOf identified, lateral, evOf courseA, evOf patternA, evOf courseB,
        evOf patternB, evOf vfrRotor, evOf otherRotor, evOf advDue, evOf advIss, evOf alertDue,
        evOf alertIss⟩, ?_⟩ h
    simp only [Radar.words, serviceOf_code (w := service) (maskOf_get hm 0),
        separationOf_code (w := method) (maskOf_get hm 1),
        findingOf_code (w := vis) (maskOf_get hm 2), evOf_code (w := isr) (maskOf_get hm 4),
        evOf_code (w := resolved) (maskOf_get hm 5), evOf_code (w := identified) (maskOf_get hm 6),
        evOf_code (w := courseA) (maskOf_get hm 8), evOf_code (w := patternA) (maskOf_get hm 9),
        evOf_code (w := courseB) (maskOf_get hm 10), evOf_code (w := patternB) (maskOf_get hm 11),
        evOf_code (w := vfrRotor) (maskOf_get hm 12),
        evOf_code (w := otherRotor) (maskOf_get hm 13), evOf_code (w := advDue) (maskOf_get hm 14),
        evOf_code (w := advIss) (maskOf_get hm 15), evOf_code (w := alertDue) (maskOf_get hm 16),
        evOf_code (w := alertIss) (maskOf_get hm 17)]
  · rfl

end Demos.ATC.Terminal
