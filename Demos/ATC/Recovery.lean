module

public import Demos.ATC.AuthorityProof

@[expose] public section

/-! The host binds a generation to a fixed airport and episode table.  An
independent delivery record supplies the intended episode.  Sequence numbers
are unbounded and start at one across the entire authority. -/

namespace Demos.ATC.Recovery

open Authority

structure Packet (ι : Type) where
  generation : Nat
  sequence : Nat
  destination : ι
  request : Request ι
  deriving DecidableEq, Repr

inductive Repetition where
  | stop
  | acknowledgeLast
  deriving DecidableEq, Repr

inductive Receipt where
  | processed (reply : Reply)
  | duplicate
  | blocked
  deriving DecidableEq, Repr

structure Cursor {ι : Type} (c : Setup ι) (g : Nat) where
  book : Book ι
  count : Nat
  last : Option (Request ι)
  blocked : Bool

variable {ι : Type}

def packet (g n : Nat) (q : Request ι) : Packet ι :=
  ⟨g, n + 1, q.episode, q⟩

def number (g : Nat) : Nat → List (Request ι) → List (Packet ι)
  | _, [] => []
  | n, q :: qs => packet g n q :: number g (n + 1) qs

variable [DecidableEq ι]

def fits (g n : Nat) (p : Packet ι) : Bool :=
  decide (p.generation = g ∧ p.sequence = n + 1 ∧ p.destination = p.request.episode)

theorem fits_iff (g n : Nat) (p : Packet ι) :
    fits g n p = true ↔ p = packet g n p.request := by
  cases p
  simp [fits, packet]

def receive (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (p : Packet ι) : Cursor c g × Receipt :=
  if s.blocked then (s, .blocked)
  else if fits g s.count p then
    (⟨advance c s.book p.request, s.count + 1, some p.request, false⟩,
     .processed (answer c s.book p.request))
  else if policy = .acknowledgeLast ∧ p.generation = g ∧ p.destination = p.request.episode ∧
      p.sequence = s.count ∧ s.last = some p.request then
    (s, .duplicate)
  else ({ s with blocked := true }, .blocked)

/-- The trusted log contains every processed request, including refusals.
Transport retries do not add a second record. -/
def snapshot (c : Setup ι) (g : Nat) (qs : List (Request ι)) : Cursor c g :=
  ⟨execute c qs, qs.length, qs.getLast?, false⟩

def ordered (g : Nat) : Nat → List (Packet ι) → Bool
  | _, [] => true
  | n, p :: ps => fits g n p && ordered g (n + 1) ps

/-- The independent high-water mark is the last durable sequence number,
or zero for a new generation.  The host authenticates the log contents. -/
def restore (c : Setup ι) (g mark : Nat) (ps : List (Packet ι)) : Option (Cursor c g) :=
  if ps.length = mark ∧ ordered g 0 ps = true then
    some (snapshot c g (ps.map Packet.request))
  else none

theorem ordered_iff (g n : Nat) (ps : List (Packet ι)) :
    ordered g n ps = true ↔ ps = number g n (ps.map Packet.request) := by
  induction ps generalizing n with
  | nil => simp [ordered, number]
  | cons p ps ih => simp [ordered, fits_iff, number, ih]

omit [DecidableEq ι] in
theorem number_spec (g n : Nat) (qs : List (Request ι)) :
    (number g n qs).map Packet.request = qs ∧ (number g n qs).length = qs.length := by
  induction qs generalizing n with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih => simp [number, packet, (ih (n + 1)).1, (ih (n + 1)).2]

theorem restore_iff (c : Setup ι) (g mark : Nat) (ps : List (Packet ι)) (s : Cursor c g) :
    restore c g mark ps = some s ↔
      ∃ qs, ps = number g 0 qs ∧ mark = qs.length ∧ s = snapshot c g qs := by
  constructor
  · intro yes
    unfold restore at yes
    split at yes
    · rename_i ok
      exact ⟨ps.map Packet.request, (ordered_iff g 0 ps).mp ok.2,
        by rw [List.length_map, ok.1], (Option.some.inj yes).symm⟩
    · contradiction
  · rintro ⟨qs, rfl, rfl, rfl⟩
    have spec := number_spec g 0 qs
    simp [restore, ordered_iff, spec.1, spec.2]

theorem receive_next (policy : Repetition) (c : Setup ι) (g : Nat)
    (qs : List (Request ι)) (q : Request ι) :
    receive policy c g (snapshot c g qs) (packet g qs.length q) =
      (snapshot c g (qs ++ [q]), .processed (answer c (execute c qs) q)) := by
  simp [receive, packet, snapshot, fits, execute, List.foldl_append]

theorem restore_next (policy : Repetition) (c : Setup ι) (g mark : Nat)
    (ps : List (Packet ι)) (s : Cursor c g)
    (ok : restore c g mark ps = some s) (q : Request ι) :
    (receive policy c g s (packet g mark q)).2 = .processed .ok ↔
      Allows c (ledger c (ps.map Packet.request)) q := by
  obtain ⟨qs, rfl, rfl, rfl⟩ := (restore_iff c g mark ps s).mp ok
  rw [receive_next, (number_spec g 0 qs).1]
  simp only [Receipt.processed.injEq, next_iff]

theorem stale (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g) (p : Packet ι)
    (bad : fits g s.count p = false) :
    let result := receive policy c g s p
    result.1.book = s.book ∧ result.1.count = s.count ∧ result.1.last = s.last ∧
    (result.2 = .blocked ∨ result.2 = .duplicate) := by
  simp only [receive, bad, Bool.false_eq_true, ite_false]
  split
  · simp
  · split <;> simp

theorem blocked_stays (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (lost : s.blocked = true) (p : Packet ι) :
    receive policy c g s p = (s, .blocked) := by
  simp [receive, lost]

def consume (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (ps : List (Packet ι)) : Cursor c g :=
  ps.foldl (fun t p => (receive policy c g t p).1) s

theorem resume (policy : Repetition) (c : Setup ι) (g : Nat)
    (qs rest : List (Request ι)) :
    consume policy c g (snapshot c g qs) (number g qs.length rest) =
      snapshot c g (qs ++ rest) := by
  induction rest generalizing qs with
  | nil => simp [consume, number]
  | cons q rest ih =>
    rw [number, consume, List.foldl_cons, receive_next]
    have eq := ih (qs ++ [q])
    simpa [consume] using eq

theorem restart (policy : Repetition) (c : Setup ι) (g mark : Nat)
    (ps : List (Packet ι)) (s : Cursor c g)
    (ok : restore c g mark ps = some s) (rest : List (Request ι)) :
    consume policy c g s (number g mark rest) =
      snapshot c g (ps.map Packet.request ++ rest) := by
  obtain ⟨qs, rfl, rfl, rfl⟩ := (restore_iff c g mark ps s).mp ok
  rw [resume, (number_spec g 0 qs).1]

theorem duplicate_iff (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (p : Packet ι) :
    (receive policy c g s p).2 = .duplicate ↔
      s.blocked = false ∧ policy = .acknowledgeLast ∧ p.generation = g ∧
        p.destination = p.request.episode ∧ p.sequence = s.count ∧ s.last = some p.request := by
  unfold receive fits
  split
  · simp_all
  · split
    · rename_i ok
      have seq := (of_decide_eq_true ok).2.1
      simp [seq]
    · split <;> simp_all

theorem blocked_stream (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (lost : s.blocked = true) (ps : List (Packet ι)) : consume policy c g s ps = s := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [consume, List.foldl_cons, blocked_stays policy c g s lost p]
    exact ih

theorem invalid_blocks (policy : Repetition) (c : Setup ι) (g : Nat)
    (s : Cursor c g) (p : Packet ι)
    (bad : fits g s.count p = false)
    (mismatch : policy = .stop ∨ p.generation ≠ g ∨ p.destination ≠ p.request.episode ∨
      p.sequence ≠ s.count ∨ s.last ≠ some p.request) :
    (receive policy c g s p).1.blocked = true ∧ (receive policy c g s p).2 = .blocked := by
  simp only [receive, bad, Bool.false_eq_true, ite_false]
  split
  · exact ⟨by assumption, rfl⟩
  · split
    · grind
    · exact ⟨rfl, rfl⟩

theorem unchanged_or_blocked (policy : Repetition) (c : Setup ι) (g : Nat)
    (s : Cursor c g) (p : Packet ι) (bad : fits g s.count p = false) :
    (receive policy c g s p).1 = s ∨
      (receive policy c g s p).1 = { s with blocked := true } := by
  simp only [receive, bad, Bool.false_eq_true, ite_false]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- Every packet stream, including one with retries or bad records, processes
a consecutively numbered subsequence.  At each prefix the authority equals
ordinary execution on exactly those requests. -/
theorem consume_history (policy : Repetition) (c : Setup ι) (g : Nat)
    (qs : List (Request ι)) (ps : List (Packet ι)) :
    ∃ rest, (number g qs.length rest).Sublist ps ∧
      let out := consume policy c g (snapshot c g qs) ps
      out.book = execute c (qs ++ rest) ∧ out.count = (qs ++ rest).length ∧
      out.last = (qs ++ rest).getLast? := by
  induction ps generalizing qs with
  | nil => exact ⟨[], .slnil, by simp [consume, snapshot]⟩
  | cons p ps ih =>
    have eq : consume policy c g (snapshot c g qs) (p :: ps) =
        consume policy c g (receive policy c g (snapshot c g qs) p).1 ps := rfl
    rw [eq]
    cases valid : fits g qs.length p with
    | true =>
      obtain ⟨rest, sub, out⟩ := ih (qs ++ [p.request])
      refine ⟨p.request :: rest, ?_, ?_⟩
      · rw [number, ← (fits_iff _ _ _).mp valid]
        exact .cons_cons _ (by simpa using sub)
      · have next := receive_next policy c g qs p.request
        rw [← (fits_iff _ _ _).mp valid] at next
        rw [next]
        simpa using out
    | false =>
      rcases unchanged_or_blocked policy c g (snapshot c g qs) p valid with eq' | eq'
      · rw [eq']
        obtain ⟨rest, sub, out⟩ := ih qs
        exact ⟨rest, .cons _ sub, out⟩
      · rw [eq', blocked_stream _ _ _ _ rfl]
        exact ⟨[], List.nil_sublist _, by simp [snapshot]⟩

theorem processed_iff (policy : Repetition) (c : Setup ι) (g : Nat) (s : Cursor c g)
    (p : Packet ι) (d : Reply) :
    (receive policy c g s p).2 = .processed d ↔
      s.blocked = false ∧ fits g s.count p = true ∧ answer c s.book p.request = d := by
  unfold receive
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem stream_sound (policy : Repetition) (c : Setup ι) (g : Nat) (ps : List (Packet ι)) :
    let s := consume policy c g (snapshot c g []) ps
    ∃ qs, (number g 0 qs).Sublist ps ∧ s.count = qs.length ∧
      Authority.Represents c s.book (ledger c qs) ∧ Authority.Authorized c (ledger c qs) ∧
      ∀ p, (receive policy c g s p).2 = .processed .ok ↔
        s.blocked = false ∧ p = packet g qs.length p.request ∧ Allows c (ledger c qs) p.request := by
  obtain ⟨qs, sub, book, count, _⟩ := consume_history policy c g [] ps
  simp only [List.nil_append] at book count
  obtain ⟨rep, auth⟩ := execute_sound c qs
  refine ⟨qs, sub, count, by rw [book]; exact rep, auth, fun p => ?_⟩
  rw [processed_iff, count, fits_iff, book, next_iff]

end Demos.ATC.Recovery
