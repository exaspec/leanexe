module

public import Demos.ATC.Journal

@[expose] public section

/-! The framing is injective, the phase of each stream is its position in a complete stream or
4 when no continuation completes it, and the state word after any list of pairs holds both
phases and whether the streams differ.  The verdict of a comparison is 3 exactly when the records
agree, and after the first `n` pairs exactly when they agree and every pair of the reference
record was compared.  A deterministic monitor replays equal records to equal states and results
at every interruption point and on continuation, and states that the step treats as equivalent
stay equivalent. -/

namespace Demos.ATC.Journal

/-! Lists. -/

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons x r ih =>
    rw [List.reverse_cons]
    exact snoc _ _ ih

/-- Two lists that hold no `x` before it agree before it and after it. -/
theorem split_first {α : Type} {x : α} {a b c d : List α} (ha : x ∉ a) (hb : x ∉ b)
    (h : a ++ x :: c = b ++ x :: d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y b =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [h.1]; exact List.mem_cons_self) hb
  | cons y a ih =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [← h.1]; exact List.mem_cons_self) ha
    | cons z b =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨e, f⟩ := ih (fun m => ha (List.mem_cons_of_mem _ m))
        (fun m => hb (List.mem_cons_of_mem _ m)) h
      exact ⟨by rw [e], f⟩

/-! The framing. -/

theorem byte_lt (b : UInt8) : b.toUInt64 < 256 := by
  have := b.toNat_lt
  simp [UInt64.lt_iff_toNat_lt]
  omega

theorem byte_back {t : UInt64} (h : t < 256) : t.toUInt8.toUInt64 = t := by
  have all : ∀ n < 256, ((UInt64.ofNat n).toUInt8).toUInt64 = UInt64.ofNat n := by
    decide +kernel
  have e := all t.toNat (by simpa [UInt64.lt_iff_toNat_lt] using h)
  rwa [UInt64.ofNat_toNat] at e

/-- No token from 256 up is a byte. -/
theorem not_mem_bytes {t : UInt64} (ht : 256 ≤ t) (bs : List UInt8) :
    t ∉ bs.map UInt8.toUInt64 := by
  simp only [List.mem_map, not_exists, not_and]
  intro b _ e
  have := byte_lt b
  rw [e] at this
  exact absurd ht (UInt64.not_le.mpr this)

theorem frames_cons (f : List UInt8) (fs : List (List UInt8)) :
    frames (f :: fs) = frame f ++ frames fs := by
  simp [frames]

theorem frames_append (fs gs : List (List UInt8)) : frames (fs ++ gs) = frames fs ++ frames gs := by
  simp [frames]

/-- No token above 256 occurs in frames. -/
theorem not_mem_frames {t : UInt64} (ht : 256 < t) (fs : List (List UInt8)) : t ∉ frames fs := by
  induction fs with
  | nil => simp [frames]
  | cons f fs ih =>
    rw [frames_cons, frame]
    simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨not_mem_bytes (UInt64.le_of_lt ht) f, fun e => ?_⟩, ih⟩
    rw [e] at ht
    exact absurd ht (by decide)

theorem endRecord_not_mem_frames (fs : List (List UInt8)) : endRecord ∉ frames fs :=
  not_mem_frames (by decide) fs

theorem pad_not_mem_encode (r : Record) : pad ∉ encode r := by
  simp only [encode, List.mem_append, List.mem_singleton, not_or]
  exact ⟨not_mem_frames (by decide) _, by decide⟩

theorem bytes_inj : ∀ {f g : List UInt8}, f.map UInt8.toUInt64 = g.map UInt8.toUInt64 → f = g
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: f, b :: g, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt8.toUInt64_inj.mp h.1, bytes_inj h.2]

/-- The framing is injective: equal frames come from equal lists of byte lists. -/
theorem frames_inj : ∀ {fs gs : List (List UInt8)}, frames fs = frames gs → fs = gs
  | [], [], _ => rfl
  | [], g :: gs, h => by simp [frames, frame] at h
  | f :: fs, [], h => by simp [frames, frame] at h
  | f :: fs, g :: gs, h => by
    simp only [frames_cons, frame, List.append_assoc, List.singleton_append] at h
    obtain ⟨e, rest⟩ := split_first (not_mem_bytes (by decide) f) (not_mem_bytes (by decide) g) h
    rw [bytes_inj e, frames_inj rest]

/-- The encoding of records is injective. -/
theorem encode_inj {r c : Record} (h : encode r = encode c) : r = c := by
  have h' := frames_inj (List.append_cancel_right h)
  cases r
  cases c
  simp only [List.cons.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

/-- Agreement is equality of the configuration and of the list of events. -/
theorem agree_iff (r c : Record) : Agree r c ↔ r.config = c.config ∧ r.events = c.events := by
  cases r
  cases c
  simp [Agree]

/-- No record's tokens are a proper prefix of another record's, since `endRecord` occurs only at
the end. -/
theorem encode_prefix {r c : Record} (h : encode r <+: encode c) : r = c := by
  obtain ⟨t, ht⟩ := h
  induction t using snoc_induction with
  | nil => exact encode_inj (by simpa using ht)
  | snoc t x _ =>
    exfalso
    have e : (encode r ++ t) ++ [x] = frames (c.config :: c.events) ++ [endRecord] := by
      rw [List.append_assoc]
      exact ht
    have mem : endRecord ∈ encode r ++ t := List.mem_append_left t (by simp [encode])
    rw [(List.append_inj' e rfl).1] at mem
    exact endRecord_not_mem_frames _ mem

theorem frames_length (fs : List (List UInt8)) :
    (frames fs).length = (fs.map List.length).sum + fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp [frames_cons, frame, ih]
    omega

/-- The number of tokens of a record: one for each byte, one for the end of each frame, and one
for the end of the record. -/
theorem encode_length (r : Record) :
    (encode r).length =
      r.config.length + (r.events.map List.length).sum + r.events.length + 2 := by
  simp [encode, frames_length]
  omega

/-- Padding after streams without `pad` cancels. -/
theorem pad_cancel : ∀ {w₁ w₂ : List UInt64} {k j : Nat}, pad ∉ w₁ → pad ∉ w₂ →
    w₁ ++ List.replicate k pad = w₂ ++ List.replicate j pad → w₁ = w₂
  | [], [], _, _, _, _, _ => rfl
  | [], y :: w₂, k, _, _, h₂, h => by
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [← h.1]; exact List.mem_cons_self) h₂
  | y :: w₁, [], _, j, h₁, _, h => by
    cases j with
    | zero => simp at h
    | succ j =>
      simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [h.1]; exact List.mem_cons_self) h₁
  | y :: w₁, z :: w₂, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [pad_cancel (fun m => h₁ (List.mem_cons_of_mem _ m))
      (fun m => h₂ (List.mem_cons_of_mem _ m)) h]

/-! The phase of one stream. -/

/-- The phase of a stream after its tokens, from 0. -/
def phaseRun (w : List UInt64) : UInt64 := w.foldl advance 0

theorem phaseRun_append (w q : List UInt64) : phaseRun (w ++ q) = q.foldl advance (phaseRun w) := by
  simp [phaseRun, List.foldl_append]

theorem phaseRun_snoc (w : List UInt64) (t : UInt64) :
    phaseRun (w ++ [t]) = advance (phaseRun w) t := by
  simp [phaseRun_append]

theorem advance_le (p t : UInt64) : advance p t ≤ 4 := by
  unfold advance
  repeat' split
  all_goals decide

theorem advance_four (t : UInt64) : advance 4 t = 4 := by
  simp [advance]

theorem advance_ne_zero (p t : UInt64) : advance p t ≠ 0 := by
  unfold advance
  repeat' split
  all_goals decide

theorem phase_cases {p : UInt64} (h : p ≤ 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_ofNat] at h ⊢
  omega

theorem phaseRun_le (w : List UInt64) : phaseRun w ≤ 4 := by
  induction w using snoc_induction with
  | nil => decide
  | snoc w t _ => rw [phaseRun_snoc]; exact advance_le _ _

theorem foldl_four (q : List UInt64) : q.foldl advance 4 = 4 := by
  induction q with
  | nil => rfl
  | cons t q ih => simp only [List.foldl_cons, advance_four, ih]

theorem advance_eq_one (p t : UInt64) : advance p t = 1 ↔ t = endFrame ∧ p ≤ 2 := by
  unfold advance endFrame
  repeat' split
  all_goals
    simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

theorem advance_eq_two (p t : UInt64) : advance p t = 2 ↔ t < 256 ∧ p ≤ 2 := by
  unfold advance
  repeat' split
  all_goals
    simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

theorem advance_eq_three (p t : UInt64) :
    advance p t = 3 ↔ (t = endRecord ∧ p = 1) ∨ (t = pad ∧ p = 3) := by
  unfold advance endRecord pad
  repeat' split
  all_goals
    simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

theorem low_cases {p : UInt64} (h : p ≤ 2) : p = 0 ∨ p = 1 ∨ p = 2 := by
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_ofNat] at h ⊢
  omega

theorem foldl_frame {p : UInt64} (hp : p ≤ 2) (bs : List UInt8) :
    (frame bs).foldl advance p = 1 := by
  induction bs generalizing p with
  | nil => exact (advance_eq_one p endFrame).mpr ⟨rfl, hp⟩
  | cons b bs ih =>
    simp only [frame, List.map_cons, List.cons_append, List.foldl_cons]
    rw [(advance_eq_two p _).mpr ⟨byte_lt b, hp⟩]
    exact ih (by decide)

theorem foldl_frames {p : UInt64} (hp : p ≤ 2) (f : List UInt8) (fs : List (List UInt8)) :
    (frames (f :: fs)).foldl advance p = 1 := by
  induction fs generalizing f p with
  | nil => simpa [frames] using foldl_frame hp f
  | cons g gs ih =>
    rw [frames_cons, List.foldl_append, foldl_frame hp]
    exact ih (by decide) g

theorem foldl_pads (k : Nat) : (List.replicate k pad).foldl advance 3 = 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl

theorem phaseRun_complete {w : List UInt64} (h : Complete w) : phaseRun w = 3 := by
  obtain ⟨r, k, rfl⟩ := h
  rw [phaseRun_append, encode, phaseRun_append]
  simp only [phaseRun]
  rw [foldl_frames (by decide)]
  exact foldl_pads k

/-- Each phase determines the form of the stream. -/
theorem shapes (w : List UInt64) :
    (phaseRun w = 0 → w = []) ∧
      (phaseRun w = 1 → ∃ f fs, w = frames (f :: fs)) ∧
      (phaseRun w = 2 → ∃ fs cs, cs ≠ [] ∧ w = frames fs ++ cs.map UInt8.toUInt64) ∧
      (phaseRun w = 3 → Complete w) := by
  induction w using snoc_induction with
  | nil =>
    exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  | snoc w t ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    rw [phaseRun_snoc]
    refine ⟨fun h => absurd h (advance_ne_zero _ _), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, hp⟩ := (advance_eq_one _ _).mp h
      rcases low_cases hp with hp | hp | hp
      · rw [i0 hp]
        exact ⟨[], [], rfl⟩
      · obtain ⟨f, fs, rfl⟩ := i1 hp
        exact ⟨f, fs ++ [[]], by rw [← List.cons_append, frames_append]; rfl⟩
      · obtain ⟨fs, cs, _, rfl⟩ := i2 hp
        cases fs with
        | nil => exact ⟨cs, [], by simp [frames, frame]⟩
        | cons f fs =>
          refine ⟨f, fs ++ [cs], ?_⟩
          rw [← List.cons_append, frames_append]
          simp [frames, frame]
    · obtain ⟨ht, hp⟩ := (advance_eq_two _ _).mp h
      rcases low_cases hp with hp | hp | hp
      · rw [i0 hp]
        exact ⟨[], [t.toUInt8], by simp, by simp [frames, byte_back ht]⟩
      · obtain ⟨f, fs, rfl⟩ := i1 hp
        exact ⟨f :: fs, [t.toUInt8], by simp, by simp [byte_back ht]⟩
      · obtain ⟨fs, cs, _, rfl⟩ := i2 hp
        exact ⟨fs, cs ++ [t.toUInt8], by simp, by simp [byte_back ht]⟩
    · rcases (advance_eq_three _ _).mp h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · obtain ⟨f, fs, rfl⟩ := i1 hp
        exact ⟨⟨f, fs⟩, 0, by simp [encode]⟩
      · obtain ⟨r, k, rfl⟩ := i3 hp
        exact ⟨r, k + 1, by rw [List.replicate_succ', List.append_assoc]⟩

/-- A stream is complete exactly when its phase is 3. -/
theorem complete_iff (w : List UInt64) : Complete w ↔ phaseRun w = 3 :=
  ⟨phaseRun_complete, (shapes w).2.2.2⟩

/-- A stream is a prefix of a complete stream exactly when its phase is not 4. -/
theorem extendable_iff (w : List UInt64) : Extendable w ↔ phaseRun w ≠ 4 := by
  constructor
  · rintro ⟨q, hq⟩ h4
    have := phaseRun_complete hq
    rw [phaseRun_append, h4, foldl_four] at this
    exact absurd this (by decide)
  · intro h
    rcases phase_cases (phaseRun_le w) with hp | hp | hp | hp | hp
    · exact ⟨[endFrame, endRecord], (complete_iff _).mpr (by rw [phaseRun_append, hp]; rfl)⟩
    · exact ⟨[endRecord], (complete_iff _).mpr (by rw [phaseRun_append, hp]; rfl)⟩
    · exact ⟨[endFrame, endRecord], (complete_iff _).mpr (by rw [phaseRun_append, hp]; rfl)⟩
    · exact ⟨[], (complete_iff _).mpr (by simpa using hp)⟩
    · exact absurd hp h

instance (w : List UInt64) : Decidable (Complete w) :=
  decidable_of_iff _ (complete_iff w).symm

instance (w : List UInt64) : Decidable (Extendable w) :=
  decidable_of_iff _ (extendable_iff w).symm

theorem getLast_frames (f : List UInt8) (fs : List (List UInt8)) :
    (frames (f :: fs)).getLast? = some endFrame := by
  induction fs generalizing f with
  | nil => simp [frames, frame]
  | cons g gs ih =>
    rw [frames_cons, List.getLast?_append, ih]
    rfl

/-- The phase of a stream is its position by `prefixPhase` when some continuation completes it,
and 4 otherwise. -/
theorem phaseRun_eq (w : List UInt64) :
    phaseRun w = if Extendable w then prefixPhase w else 4 := by
  obtain ⟨i0, i1, i2, i3⟩ := shapes w
  by_cases e : Extendable w
  · rw [ite_eq_left e]
    have h4 := (extendable_iff w).mp e
    rcases phase_cases (phaseRun_le w) with hp | hp | hp | hp | hp
    · rw [hp, i0 hp]
      rfl
    · obtain ⟨f, fs, rfl⟩ := i1 hp
      rw [hp, prefixPhase, ite_eq_right (by simp [frames, frame]),
        ite_eq_right (endRecord_not_mem_frames _), ite_eq_left (getLast_frames f fs)]
    · obtain ⟨fs, cs, ne, rfl⟩ := i2 hp
      have last : (frames fs ++ cs.map UInt8.toUInt64).getLast? =
          some (cs.getLast ne).toUInt64 := by
        rw [List.getLast?_append, List.getLast?_map, List.getLast?_eq_some_getLast ne]
        rfl
      have lt := byte_lt (cs.getLast ne)
      rw [hp, prefixPhase, ite_eq_right (by simp [ne]), ite_eq_right ?_, ite_eq_right ?_]
      · rw [last]
        intro h
        simp only [Option.some.injEq] at h
        rw [h] at lt
        exact absurd lt (by decide)
      · simp only [List.mem_append, not_or]
        exact ⟨endRecord_not_mem_frames _, not_mem_bytes (by decide) _⟩
    · obtain ⟨r, k, rfl⟩ := i3 hp
      rw [hp, prefixPhase, ite_eq_right (by simp [encode]), ite_eq_left (by simp [encode])]
    · exact absurd hp h4
  · rw [ite_eq_right e]
    exact Decidable.not_not.mp fun h => e ((extendable_iff w).mpr h)

/-! The state word. -/

theorem run_nil : run [] = 0 := rfl

theorem run_snoc (ps : List (UInt64 × UInt64)) (p : UInt64 × UInt64) :
    run (ps ++ [p]) = (feed (run ps) p.1 p.2).1 := by
  simp [run, List.foldl_append]

theorem arith (A B m : UInt64) (hA : A < 4) (hB : B < 4) (hm : m = 0 ∨ m = 16) :
    (A + 4 * B + m) % 4 = A ∧ (A + 4 * B + m) / 4 % 4 = B ∧ (A + 4 * B + m) / 16 = m / 16 ∧
      A + 4 * B + m < 32 := by
  simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat] at hA hB hm ⊢
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem lt_four {p : UInt64} (h : p ≤ 4) (ne : p ≠ 4) : p < 4 := by
  rcases phase_cases h with rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl ne

theorem cases_four {p : UInt64} (h : p < 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat] at h ⊢
  omega

/-- The phases and the mismatch bit of a state word that the calls reach: all zero before any
pair, and afterwards both phases nonzero and equal unless the streams differed. -/
def Shaped (A B m : UInt64) : Prop :=
  (A = 0 ∧ B = 0 ∧ m = 0) ∨ (A ≠ 0 ∧ B ≠ 0 ∧ (m = 16 ∨ A = B))

theorem reachable_word {A B m : UInt64} (hA : A < 4) (hB : B < 4) (hm : m = 0 ∨ m = 16)
    (h : Shaped A B m) : reachable (A + 4 * B + m) = true := by
  revert h
  unfold Shaped
  rcases cases_four hA with rfl | rfl | rfl | rfl <;>
    rcases cases_four hB with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> decide

theorem phaseRun_ne_zero {w : List UInt64} (h : w ≠ []) : phaseRun w ≠ 0 := by
  induction w using snoc_induction with
  | nil => exact absurd rfl h
  | snoc w t _ => rw [phaseRun_snoc]; exact advance_ne_zero _ _

theorem shaped_run (ps : List (UInt64 × UInt64)) :
    Shaped (phaseRun (ps.map Prod.fst)) (phaseRun (ps.map Prod.snd))
      (if ps.map Prod.fst = ps.map Prod.snd then 0 else 16) := by
  cases ps with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | cons p ps =>
    refine .inr ⟨phaseRun_ne_zero (by simp), phaseRun_ne_zero (by simp), ?_⟩
    by_cases same : (p :: ps).map Prod.fst = (p :: ps).map Prod.snd
    · exact .inr (by rw [same])
    · exact .inl (ite_eq_right same)

/-- The state word after any list of pairs: 32 when either stream has no completion, and
otherwise both phases and the mismatch bit. -/
theorem run_eq (ps : List (UInt64 × UInt64)) :
    run ps = if phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4 then 32
      else phaseRun (ps.map Prod.fst) + 4 * phaseRun (ps.map Prod.snd) +
        (if ps.map Prod.fst = ps.map Prod.snd then 0 else 16) := by
  induction ps using snoc_induction with
  | nil => rfl
  | snoc ps p ih =>
    obtain ⟨a, b⟩ := p
    rw [run_snoc, ih]
    simp only [List.map_append, List.map_cons, List.map_nil, phaseRun_snoc,
      List.append_singleton_inj]
    by_cases bad : phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4
    · rw [ite_eq_left bad]
      have : advance (phaseRun (ps.map Prod.fst)) a = 4 ∨
          advance (phaseRun (ps.map Prod.snd)) b = 4 := by
        rcases bad with h | h
        · exact .inl (by rw [h, advance_four])
        · exact .inr (by rw [h, advance_four])
      rw [ite_eq_left this]
      rfl
    · rw [ite_eq_right bad]
      simp only [not_or] at bad
      have hA := lt_four (phaseRun_le _) bad.1
      have hB := lt_four (phaseRun_le _) bad.2
      by_cases same : ps.map Prod.fst = ps.map Prod.snd
      · rw [ite_eq_left same]
        obtain ⟨m4, d4, d16, _⟩ := arith _ _ 0 hA hB (.inl rfl)
        have sh := shaped_run ps
        rw [ite_eq_left same] at sh
        simp only [feed, reachable_word hA hB (.inl rfl) sh, ite_true, m4, d4, d16]
        by_cases inv : advance (phaseRun (ps.map Prod.fst)) a = 4 ∨
            advance (phaseRun (ps.map Prod.snd)) b = 4
        · rw [ite_eq_left inv]
          rcases inv with h | h <;> simp [h]
        · rw [ite_eq_right inv]
          simp only [not_or] at inv
          by_cases ab : a = b
          · rw [ite_eq_left (show ps.map Prod.fst = ps.map Prod.snd ∧ a = b from ⟨same, ab⟩)]
            subst ab
            simp [inv.1, inv.2]
          · rw [ite_eq_right
              (show ¬(ps.map Prod.fst = ps.map Prod.snd ∧ a = b) from fun h => ab h.2)]
            simp [inv.1, inv.2, ab]
      · rw [ite_eq_right same]
        obtain ⟨m4, d4, d16, _⟩ := arith _ _ 16 hA hB (.inr rfl)
        have sh := shaped_run ps
        rw [ite_eq_right same] at sh
        simp only [feed, reachable_word hA hB (.inr rfl) sh, ite_true, m4, d4, d16]
        by_cases inv : advance (phaseRun (ps.map Prod.fst)) a = 4 ∨
            advance (phaseRun (ps.map Prod.snd)) b = 4
        · rw [ite_eq_left inv]
          rcases inv with h | h <;> simp [h]
        · rw [ite_eq_right inv,
            ite_eq_right (show ¬(ps.map Prod.fst = ps.map Prod.snd ∧ a = b) from fun h => same h.1)]
          simp only [not_or] at inv
          simp [inv.1, inv.2]

/-- The state word after any list of pairs, in the terms of the specification: 32 when either
stream is not a prefix of a complete stream, and otherwise the position of each stream and the
mismatch bit. -/
theorem run_meaning (ps : List (UInt64 × UInt64)) :
    run ps = if Extendable (ps.map Prod.fst) ∧ Extendable (ps.map Prod.snd) then
        prefixPhase (ps.map Prod.fst) + 4 * prefixPhase (ps.map Prod.snd) +
          (if ps.map Prod.fst = ps.map Prod.snd then 0 else 16)
      else 32 := by
  rw [run_eq]
  by_cases e : Extendable (ps.map Prod.fst) ∧ Extendable (ps.map Prod.snd)
  · have h₁ : phaseRun (ps.map Prod.fst) = prefixPhase (ps.map Prod.fst) := by
      rw [phaseRun_eq, ite_eq_left e.1]
    have h₂ : phaseRun (ps.map Prod.snd) = prefixPhase (ps.map Prod.snd) := by
      rw [phaseRun_eq, ite_eq_left e.2]
    rw [ite_eq_left e,
      ite_eq_right (not_or.mpr ⟨(extendable_iff _).mp e.1, (extendable_iff _).mp e.2⟩), h₁, h₂]
  · rw [ite_eq_right e, ite_eq_left]
    by_cases e₁ : Extendable (ps.map Prod.fst)
    · exact .inr (Decidable.not_not.mp fun h => e ⟨e₁, (extendable_iff _).mpr h⟩)
    · exact .inl (Decidable.not_not.mp fun h => e₁ ((extendable_iff _).mpr h))

theorem reachable_lt {s : UInt64} (h : reachable s = true) : s < 32 := by
  unfold reachable at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · decide
  · exact h.1.1.1

/-- One list of pairs for each state word that `reachable` accepts. -/
def reached : List (List (UInt64 × UInt64)) :=
  [[], [(256, 256)], [(0, 0)], [(256, 256), (257, 257)], [(0, 1), (256, 256)], [(0, 1)],
    [(0, 1), (256, 256), (257, 257)], [(256, 0)], [(0, 256)], [(256, 256), (256, 257)],
    [(256, 256), (257, 256)], [(256, 256), (0, 257)], [(256, 256), (257, 0)]]

theorem reached_all : ∀ n, n < 32 → reachable (UInt64.ofNat n) = true →
    ∃ ps ∈ reached, run ps = UInt64.ofNat n := by
  decide +kernel

/-- `reachable` accepts exactly the state words other than the invalid state 32 that some list of
pairs reaches from the initial state word. -/
theorem reachable_iff (s : UInt64) : reachable s = true ↔ ∃ ps, run ps = s ∧ s ≠ 32 := by
  constructor
  · intro h
    have e : UInt64.ofNat s.toNat = s := UInt64.ofNat_toNat
    have lt : s.toNat < 32 := by
      have := reachable_lt h
      simpa [UInt64.lt_iff_toNat_lt] using this
    obtain ⟨ps, _, hp⟩ := reached_all s.toNat lt (by rw [e]; exact h)
    refine ⟨ps, by rw [hp, e], fun h32 => ?_⟩
    subst h32
    exact absurd h (by decide)
  · rintro ⟨ps, rfl, ne⟩
    rw [run_eq] at ne ⊢
    by_cases bad : phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4
    · rw [ite_eq_left bad] at ne
      exact absurd rfl ne
    · rw [ite_eq_right bad]
      simp only [not_or] at bad
      have hm : (if ps.map Prod.fst = ps.map Prod.snd then (0 : UInt64) else 16) = 0 ∨
          (if ps.map Prod.fst = ps.map Prod.snd then (0 : UInt64) else 16) = 16 := by
        split <;> simp
      exact reachable_word (lt_four (phaseRun_le _) bad.1) (lt_four (phaseRun_le _) bad.2) hm
        (shaped_run ps)

/-! The results of the calls. -/

theorem advance_high {p t : UInt64} (ht : 258 < t) : advance p t = 4 := by
  unfold advance
  repeat' split
  all_goals simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

/-- The code of a call is the verdict of its next state word. -/
theorem feed_code (s a b : UInt64) : (feed s a b).2 = verdict (feed s a b).1 := by
  unfold feed
  split
  · dsimp only
    split
    · decide
    · rfl
  · decide

/-- A state word that `reachable` rejects gives the invalid state 32 and code 0. -/
theorem feed_state {s : UInt64} (h : reachable s = false) (a b : UInt64) :
    feed s a b = (32, 0) := by
  simp [feed, h]

/-- A token above 258 gives the invalid state 32 and code 0. -/
theorem feed_token (s : UInt64) {a b : UInt64} (h : 258 < a ∨ 258 < b) : feed s a b = (32, 0) := by
  unfold feed
  split
  · rcases h with h | h <;> simp [advance_high h]
  · rfl

theorem verdict_le (s : UInt64) : verdict s ≤ 3 := by
  unfold verdict
  repeat' split
  all_goals decide

/-- The verdict is 0 exactly for the state words that `reachable` rejects, which include the
invalid state 32. -/
theorem verdict_zero (s : UInt64) : verdict s = 0 ↔ reachable s = false := by
  unfold verdict
  repeat' split
  all_goals simp_all

theorem feed_le (s a b : UInt64) : (feed s a b).1 ≤ 32 := by
  unfold feed
  split
  · dsimp only
    split
    · decide
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      have hA := lt_four (advance_le (s % 4) a) h.1
      have hB := lt_four (advance_le (s / 4 % 4) b) h.2
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat] at hA hB ⊢
      split <;>
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod] <;> omega
  · decide

theorem verdict_word {A B m : UInt64} (hA : A < 4) (hB : B < 4) (hm : m = 0 ∨ m = 16)
    (h : Shaped A B m) :
    verdict (A + 4 * B + m) = if m = 16 then 2 else if A = 3 ∧ B = 3 then 3 else 1 := by
  revert h
  unfold Shaped
  rcases cases_four hA with rfl | rfl | rfl | rfl <;>
    rcases cases_four hB with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> decide

/-- The code after any list of pairs: 0 when either stream has no completion, 2 when the streams
differ, 3 when both are complete and equal, and 1 otherwise. -/
theorem verdict_run (ps : List (UInt64 × UInt64)) :
    verdict (run ps) =
      if phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4 then 0
      else if ps.map Prod.fst ≠ ps.map Prod.snd then 2
      else if phaseRun (ps.map Prod.fst) = 3 ∧ phaseRun (ps.map Prod.snd) = 3 then 3
      else 1 := by
  rw [run_eq]
  by_cases bad : phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4
  · rw [ite_eq_left bad, ite_eq_left bad]
    rfl
  · rw [ite_eq_right bad, ite_eq_right bad]
    simp only [not_or] at bad
    have hA := lt_four (phaseRun_le _) bad.1
    have hB := lt_four (phaseRun_le _) bad.2
    by_cases same : ps.map Prod.fst = ps.map Prod.snd
    · have sh := shaped_run ps
      rw [ite_eq_left same] at sh
      rw [ite_eq_left same, verdict_word hA hB (.inl rfl) sh,
        ite_eq_right (show ¬(ps.map Prod.fst ≠ ps.map Prod.snd) from fun h => h same)]
      rfl
    · have sh := shaped_run ps
      rw [ite_eq_right same] at sh
      rw [ite_eq_right same, verdict_word hA hB (.inr rfl) sh, ite_eq_left same]
      rfl

/-- The code after any list of pairs, in the terms of the specification. -/
theorem verdict_meaning (ps : List (UInt64 × UInt64)) :
    verdict (run ps) =
      if ¬ (Extendable (ps.map Prod.fst) ∧ Extendable (ps.map Prod.snd)) then 0
      else if ps.map Prod.fst ≠ ps.map Prod.snd then 2
      else if Complete (ps.map Prod.fst) ∧ Complete (ps.map Prod.snd) then 3
      else 1 := by
  rw [verdict_run]
  have e₁ := extendable_iff (ps.map Prod.fst)
  have e₂ := extendable_iff (ps.map Prod.snd)
  have c₁ := complete_iff (ps.map Prod.fst)
  have c₂ := complete_iff (ps.map Prod.snd)
  by_cases h₁ : phaseRun (ps.map Prod.fst) = 4 <;> by_cases h₂ : phaseRun (ps.map Prod.snd) = 4 <;>
    simp [h₁, h₂, e₁, e₂, c₁, c₂]

/-! The comparison of two records. -/

theorem padTo_length {n : Nat} {w : List UInt64} (h : w.length ≤ n) : (padTo n w).length = n := by
  simp [padTo]
  omega

theorem streams_fst (r c : Record) :
    (streams r c).map Prod.fst =
      padTo (max (encode r).length (encode c).length) (encode r) := by
  unfold streams
  apply List.map_fst_zip
  rw [padTo_length (Nat.le_max_left _ _), padTo_length (Nat.le_max_right _ _)]
  exact Nat.le_refl _

theorem streams_snd (r c : Record) :
    (streams r c).map Prod.snd =
      padTo (max (encode r).length (encode c).length) (encode c) := by
  unfold streams
  apply List.map_snd_zip
  rw [padTo_length (Nat.le_max_left _ _), padTo_length (Nat.le_max_right _ _)]
  exact Nat.le_refl _

theorem padTo_complete (n : Nat) (r : Record) : Complete (padTo n (encode r)) :=
  ⟨r, _, rfl⟩

/-- A comparison has one pair, and so one call, for each token of the longer record. -/
theorem streams_length (r c : Record) :
    (streams r c).length = max (encode r).length (encode c).length := by
  unfold streams
  rw [List.length_zip, padTo_length (Nat.le_max_left _ _), padTo_length (Nat.le_max_right _ _),
    Nat.min_self]

/-- The pairs of a comparison determine both records. -/
theorem streams_inj {r c r' c' : Record} (h : streams r c = streams r' c') :
    r = r' ∧ c = c' := by
  have h₁ := congrArg (List.map Prod.fst) h
  have h₂ := congrArg (List.map Prod.snd) h
  rw [streams_fst, streams_fst] at h₁
  rw [streams_snd, streams_snd] at h₂
  simp only [padTo] at h₁ h₂
  exact ⟨encode_inj (pad_cancel (pad_not_mem_encode r) (pad_not_mem_encode r') h₁),
    encode_inj (pad_cancel (pad_not_mem_encode c) (pad_not_mem_encode c') h₂)⟩

/-- The comparison of two records: 3 when they agree and 2 otherwise. -/
theorem compare_eq (r c : Record) : compareRecords r c = if r = c then 3 else 2 := by
  unfold compareRecords
  rw [verdict_run, streams_fst, streams_snd, phaseRun_complete (padTo_complete _ r),
    phaseRun_complete (padTo_complete _ c)]
  by_cases e : r = c
  · subst e
    simp
  · have ne : padTo (max (encode r).length (encode c).length) (encode r) ≠
        padTo (max (encode r).length (encode c).length) (encode c) := fun h =>
      e (encode_inj (pad_cancel (pad_not_mem_encode r) (pad_not_mem_encode c) h))
    simp [ne, e]

/-- The comparison reports agreement exactly when the configuration and the list of events both
agree. -/
theorem compare_iff (r c : Record) :
    compareRecords r c = 3 ↔ r.config = c.config ∧ r.events = c.events := by
  rw [compare_eq, ← agree_iff]
  by_cases e : r = c <;> simp [e, Agree]

theorem map_injective {β : Type} {f : β → List UInt8} (hf : Function.Injective f) :
    ∀ {es fs : List β}, es.map f = fs.map f → es = fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_injective hf h.2]

/-- The host's assumption of an injective encoding, stated: records that encode a configuration
and events with injective encodings agree exactly when the configurations and the lists of events
are equal before encoding. -/
theorem compare_encoded {α β : Type} {encC : α → List UInt8} {encE : β → List UInt8}
    (hC : Function.Injective encC) (hE : Function.Injective encE) (a b : α) (es fs : List β) :
    compareRecords ⟨encC a, es.map encE⟩ ⟨encC b, fs.map encE⟩ = 3 ↔ a = b ∧ es = fs := by
  rw [compare_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨hC h₁, map_injective hE h₂⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem endRecord_mem_complete {w : List UInt64} (h : Complete w) : endRecord ∈ w := by
  obtain ⟨r, k, rfl⟩ := h
  simp [encode]

theorem take_encode {r : Record} {k n : Nat}
    (h : endRecord ∈ (encode r ++ List.replicate k pad).take n) :
    (encode r).length ≤ n ∧
      (encode r ++ List.replicate k pad).take n =
        encode r ++ List.replicate (min (n - (encode r).length) k) pad := by
  have len : (encode r).length ≤ n := by
    apply Decidable.byContradiction
    intro lt
    simp only [Nat.not_le] at lt
    have hle : n ≤ (frames (r.config :: r.events)).length := by
      simp [encode] at lt
      omega
    rw [encode, List.append_assoc, List.take_append_of_le_length hle] at h
    exact endRecord_not_mem_frames _ (List.mem_of_mem_take h)
  refine ⟨len, ?_⟩
  rw [List.take_append, List.take_of_length_le len, List.take_replicate]

/-- After the first `n` pairs of a comparison, the code is 3 exactly when the records agree and
every pair of the reference record has been compared. -/
theorem verdict_prefix (r c : Record) (n : Nat) :
    verdict (run ((streams r c).take n)) = 3 ↔ Agree r c ∧ (encode r).length ≤ n := by
  rw [verdict_run, List.map_take, List.map_take, streams_fst, streams_snd]
  constructor
  · intro h
    have h3 : phaseRun ((padTo (max (encode r).length (encode c).length) (encode r)).take n) = 3 ∧
        phaseRun ((padTo (max (encode r).length (encode c).length) (encode c)).take n) = 3 ∧
        (padTo (max (encode r).length (encode c).length) (encode r)).take n =
          (padTo (max (encode r).length (encode c).length) (encode c)).take n := by
      by_cases bad : phaseRun ((padTo (max (encode r).length (encode c).length)
          (encode r)).take n) = 4 ∨ phaseRun ((padTo (max (encode r).length (encode c).length)
          (encode c)).take n) = 4
      · rw [ite_eq_left bad] at h
        exact absurd h (by decide)
      · rw [ite_eq_right bad] at h
        by_cases ne : (padTo (max (encode r).length (encode c).length) (encode r)).take n ≠
            (padTo (max (encode r).length (encode c).length) (encode c)).take n
        · rw [ite_eq_left ne] at h
          exact absurd h (by decide)
        · rw [ite_eq_right ne] at h
          by_cases both : phaseRun ((padTo (max (encode r).length (encode c).length)
              (encode r)).take n) = 3 ∧ phaseRun ((padTo (max (encode r).length
              (encode c).length) (encode c)).take n) = 3
          · exact ⟨both.1, both.2, Decidable.not_not.mp ne⟩
          · rw [ite_eq_right both] at h
            exact absurd h (by decide)
    obtain ⟨p₁, p₂, same⟩ := h3
    obtain ⟨l₁, e₁⟩ := take_encode (endRecord_mem_complete ((complete_iff _).mpr p₁))
    obtain ⟨_, e₂⟩ := take_encode (endRecord_mem_complete ((complete_iff _).mpr p₂))
    simp only [padTo] at same
    rw [e₁, e₂] at same
    exact ⟨encode_inj (pad_cancel (pad_not_mem_encode r) (pad_not_mem_encode c) same), l₁⟩
  · rintro ⟨rfl, len⟩
    have hc : Complete ((padTo (max (encode r).length (encode r).length) (encode r)).take n) := by
      unfold padTo
      rw [List.take_append, List.take_of_length_le len, List.take_replicate]
      exact ⟨r, _, rfl⟩
    rw [ite_eq_right (by simp [(extendable_iff _).mp ⟨[], by simpa using hc⟩] :
        ¬(phaseRun _ = 4 ∨ phaseRun _ = 4)), ite_eq_right (by simp),
      ite_eq_left ⟨phaseRun_complete hc, phaseRun_complete hc⟩]

/-- Before the reference record's end, agreeing records give code 1. -/
theorem prefix_incomplete {r c : Record} (h : Agree r c) {n : Nat} (lt : n < (encode r).length) :
    verdict (run ((streams r c).take n)) = 1 := by
  have e : r = c := h
  subst e
  rw [verdict_meaning, List.map_take, List.map_take, streams_fst, streams_snd, Nat.max_self]
  have ext : Extendable ((padTo (encode r).length (encode r)).take n) :=
    ⟨_, by rw [List.take_append_drop]; exact padTo_complete _ r⟩
  have nc : ¬ Complete ((padTo (encode r).length (encode r)).take n) :=
    fun hc => absurd (take_encode (endRecord_mem_complete hc)).1 (Nat.not_le.mpr lt)
  simp [ext, nc]

/-- Before the reference record's end, the code is never agreement. -/
theorem prefix_not_agree (r c : Record) {n : Nat} (h : n < (encode r).length) :
    verdict (run ((streams r c).take n)) ≠ 3 := fun e =>
  absurd ((verdict_prefix r c n).mp e).2 (Nat.not_le.mpr h)

theorem invalid_extend {w q : List UInt64} (h : phaseRun w = 4) : phaseRun (w ++ q) = 4 := by
  rw [phaseRun_append, h, foldl_four]

/-- A mismatch persists: after code 2, every later code is 2 or, on a malformed token, 0. -/
theorem differ_persists {ps : List (UInt64 × UInt64)} (h : verdict (run ps) = 2)
    (qs : List (UInt64 × UInt64)) :
    verdict (run (ps ++ qs)) = 2 ∨ verdict (run (ps ++ qs)) = 0 := by
  rw [verdict_run] at h ⊢
  simp only [List.map_append]
  by_cases bad : phaseRun (ps.map Prod.fst ++ qs.map Prod.fst) = 4 ∨
      phaseRun (ps.map Prod.snd ++ qs.map Prod.snd) = 4
  · exact .inr (ite_eq_left bad)
  · rw [ite_eq_right bad]
    left
    have ne : ps.map Prod.fst ≠ ps.map Prod.snd := by
      intro e
      by_cases b : phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4
      · rw [ite_eq_left b] at h
        exact absurd h (by decide)
      · rw [ite_eq_right b, ite_eq_right (fun n => n e)] at h
        split at h <;> exact absurd h (by decide)
    have ne' : ps.map Prod.fst ++ qs.map Prod.fst ≠ ps.map Prod.snd ++ qs.map Prod.snd :=
      fun e => ne (List.append_inj_left e (by simp))
    rw [ite_eq_left ne']

/-- An invalid state persists. -/
theorem invalid_persists {ps : List (UInt64 × UInt64)} (h : verdict (run ps) = 0)
    (qs : List (UInt64 × UInt64)) : verdict (run (ps ++ qs)) = 0 := by
  rw [verdict_run] at h ⊢
  simp only [List.map_append]
  by_cases b : phaseRun (ps.map Prod.fst) = 4 ∨ phaseRun (ps.map Prod.snd) = 4
  · rcases b with b | b
    · exact ite_eq_left (.inl (invalid_extend b))
    · exact ite_eq_left (.inr (invalid_extend b))
  · rw [ite_eq_right b] at h
    split at h
    · exact absurd h (by decide)
    · split at h <;> exact absurd h (by decide)

theorem outputsFrom_length (s : UInt64) (ps : List (UInt64 × UInt64)) :
    (outputsFrom s ps).length = ps.length := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp [outputsFrom, ih]

theorem outputs_length (ps : List (UInt64 × UInt64)) : (outputs ps).length = ps.length :=
  outputsFrom_length 0 ps

theorem outputsFrom_get (s : UInt64) (ps : List (UInt64 × UInt64)) (n : Nat) (lt : n < ps.length) :
    (outputsFrom s ps)[n]'(by rw [outputsFrom_length]; exact lt) =
      feed ((ps.take n).foldl (fun s p => (feed s p.1 p.2).1) s) ps[n].1 ps[n].2 := by
  induction ps generalizing s n with
  | nil => simp at lt
  | cons p ps ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [outputsFrom, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih _ m (by simpa using lt)

/-- The results of call `n`: the state word after the first `n + 1` pairs and its code. -/
theorem outputs_get (ps : List (UInt64 × UInt64)) (n : Nat) (lt : n < ps.length) :
    (outputs ps)[n]'(by rw [outputs_length]; exact lt) =
      (run (ps.take (n + 1)), verdict (run (ps.take (n + 1)))) := by
  have e := outputsFrom_get 0 ps n lt
  have step : run (ps.take (n + 1)) = (feed (run (ps.take n)) ps[n].1 ps[n].2).1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, run_snoc]
  calc (outputs ps)[n]'(by rw [outputs_length]; exact lt)
      = (outputsFrom 0 ps)[n]'(by rw [outputsFrom_length]; exact lt) := rfl
    _ = _ := by
      rw [e, step]
      exact Prod.ext rfl (feed_code _ _ _)

/-- The code of the last call of a comparison is its verdict. -/
theorem last_output (r c : Record) :
    (outputs (streams r c)).getLast? = some (run (streams r c), compareRecords r c) := by
  have len : 0 < (streams r c).length := by
    rw [streams_length, encode_length]
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
  have lt : (streams r c).length - 1 < (streams r c).length := Nat.sub_lt len Nat.one_pos
  rw [List.getLast?_eq_getElem?, outputs_length,
    List.getElem?_eq_getElem (by rw [outputs_length]; exact lt), outputs_get _ _ lt,
    Nat.sub_add_cancel len, List.take_of_length_le (Nat.le_refl _)]
  rfl

/-! Deterministic replay. -/

section monitor

variable {κ σ ε ρ δ : Type} (m : Monitor κ σ ε ρ)

/-- Replaying two lists of events one after the other. -/
theorem resume_append (c : κ) (s : σ) (es fs : List (List UInt8)) :
    m.resume c s (es ++ fs) =
      ((m.resume c (m.resume c s es).1 fs).1,
        (m.resume c s es).2 ++ (m.resume c (m.resume c s es).1 fs).2) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [Monitor.resume, ih]

/-- The trace lists the state after each event: entry `k` is the state after the first `k + 1`
events. -/
theorem trace_eq (c : κ) (s : σ) (es : List (List UInt8)) :
    m.trace c s es = (List.range es.length).map fun k => (m.resume c s (es.take (k + 1))).1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp [Monitor.trace, Monitor.resume, ih, List.range_succ_eq_map, Function.comp_def]

theorem trace_append (c : κ) (s : σ) (es fs : List (List UInt8)) :
    m.trace c s (es ++ fs) = m.trace c s es ++ m.trace c (m.resume c s es).1 fs := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [Monitor.trace, Monitor.resume, ih]

/-- Equal configurations and equal events give equal states and results at every interruption
point up to `n`. -/
theorem interrupt_eq {r₁ r₂ : Record} {n : Nat} (hc : r₁.config = r₂.config)
    (he : r₁.events.take n = r₂.events.take n) {k : Nat} (hk : k ≤ n) :
    m.interrupt r₁ k = m.interrupt r₂ k := by
  have : r₁.events.take k = r₂.events.take k := by
    rw [← Nat.min_eq_left hk, ← List.take_take, he, List.take_take]
  simp [Monitor.interrupt, hc, this]

/-- An interrupted replay continued with the remaining events is the whole replay: the same
final state, and the results of the interruption followed by those of the continuation. -/
theorem continue_eq (r : Record) (n : Nat) :
    let c := m.configure r.config
    (m.resume c (m.interrupt r n).1 (r.events.drop n)).1 = (m.replay r).1 ∧
      (m.interrupt r n).2 ++ (m.resume c (m.interrupt r n).1 (r.events.drop n)).2 =
        (m.replay r).2 := by
  intro c
  have := resume_append m c (m.start c) (r.events.take n) (r.events.drop n)
  rw [List.take_append_drop] at this
  rw [Monitor.replay, this]
  exact ⟨rfl, rfl⟩

/-- States that the step treats as equivalent give equal results and equivalent states on the
same events. -/
theorem resume_respects {c : κ} {R : σ → σ → Prop} (hR : m.Respects c R) {s₁ s₂ : σ}
    (h : R s₁ s₂) (es : List (List UInt8)) :
    R (m.resume c s₁ es).1 (m.resume c s₂ es).1 ∧ (m.resume c s₁ es).2 = (m.resume c s₂ es).2 := by
  induction es generalizing s₁ s₂ with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    obtain ⟨r, o⟩ := hR s₁ s₂ (m.decode e) h
    obtain ⟨r', o'⟩ := ih r
    simp only [Monitor.resume]
    exact ⟨r', by rw [o, o']⟩

/-- Duties that equivalent states share are equal after every event of a continuation. -/
theorem duties_eq {c : κ} {R : σ → σ → Prop} (hR : m.Respects c R) (duties : σ → δ)
    (hd : ∀ s₁ s₂, R s₁ s₂ → duties s₁ = duties s₂) {s₁ s₂ : σ} (h : R s₁ s₂)
    (es : List (List UInt8)) :
    (m.trace c s₁ es).map duties = (m.trace c s₂ es).map duties := by
  induction es generalizing s₁ s₂ with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨r, _⟩ := hR s₁ s₂ (m.decode e) h
    simp only [Monitor.trace, List.map_cons]
    rw [hd _ _ r, ih r]

/-- Deterministic replay and continuation.  A reference and a candidate record with the same
configuration and the same first `n` events give the same state and results at every
interruption point up to `n`.  Any state equivalent to the reference's state at the interruption
at `n` has the same duties, and continuing both with the same events gives equal results, equal
duties after every event, and equivalent states.  Continued with the reference's remaining
events, the interruption gives the uninterrupted replay. -/
theorem replay_continuation (r₁ r₂ : Record) (n : Nat) (hc : r₁.config = r₂.config)
    (he : r₁.events.take n = r₂.events.take n) (R : σ → σ → Prop)
    (hR : m.Respects (m.configure r₁.config) R) (duties : σ → δ)
    (hd : ∀ s₁ s₂, R s₁ s₂ → duties s₁ = duties s₂) (s : σ) (hs : R (m.interrupt r₁ n).1 s)
    (rest : List (List UInt8)) :
    let c := m.configure r₁.config
    (∀ k ≤ n, m.interrupt r₁ k = m.interrupt r₂ k) ∧
      duties (m.interrupt r₁ n).1 = duties s ∧
      R (m.resume c (m.interrupt r₁ n).1 rest).1 (m.resume c s rest).1 ∧
      (m.resume c (m.interrupt r₁ n).1 rest).2 = (m.resume c s rest).2 ∧
      (m.trace c (m.interrupt r₁ n).1 rest).map duties = (m.trace c s rest).map duties ∧
      (rest = r₁.events.drop n →
        (m.resume c (m.interrupt r₁ n).1 rest).1 = (m.replay r₁).1 ∧
          (m.interrupt r₁ n).2 ++ (m.resume c (m.interrupt r₁ n).1 rest).2 = (m.replay r₁).2) := by
  intro c
  obtain ⟨rs, os⟩ := resume_respects m hR hs rest
  refine ⟨fun k hk => interrupt_eq m hc he hk, hd _ _ hs, rs, os, duties_eq m hR duties hd hs rest,
    ?_⟩
  rintro rfl
  exact continue_eq m r₁ n

/-- The reference and the candidate, with the same configuration and the same first `n`
events, continued from their interruptions at `n` with the same events, give the same states,
results, and state after each event, and so the same duties. -/
theorem candidate_continuation (r₁ r₂ : Record) (n : Nat) (hc : r₁.config = r₂.config)
    (he : r₁.events.take n = r₂.events.take n) (rest : List (List UInt8)) :
    m.resume (m.configure r₁.config) (m.interrupt r₁ n).1 rest =
        m.resume (m.configure r₂.config) (m.interrupt r₂ n).1 rest ∧
      m.trace (m.configure r₁.config) (m.interrupt r₁ n).1 rest =
        m.trace (m.configure r₂.config) (m.interrupt r₂ n).1 rest := by
  rw [interrupt_eq m hc he (Nat.le_refl n), hc]
  exact ⟨rfl, rfl⟩

/-- Records that the comparison reports as agreeing replay identically: the same state and
results at every interruption point and for the whole record. -/
theorem agree_replay {r₁ r₂ : Record} (h : compareRecords r₁ r₂ = 3) :
    m.replay r₁ = m.replay r₂ ∧ ∀ n, m.interrupt r₁ n = m.interrupt r₂ n := by
  have e : r₁ = r₂ := by
    rw [compare_eq] at h
    apply Decidable.byContradiction
    intro ne
    rw [ite_eq_right ne] at h
    exact absurd h (by decide)
  subst e
  exact ⟨rfl, fun _ => rfl⟩

end monitor

end Demos.ATC.Journal
