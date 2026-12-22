module

@[expose] public section

/-! Agreement of a candidate record with a retained reference record, and deterministic replay.

A record holds a configuration, which includes its version and generation, and the complete
ordered sequence of the original events, which include destinations, rejected proposals, and
observations.  The configuration and each event are arbitrary lists of bytes, and the list of
events fixes their order and the boundaries between them.  A candidate agrees with the reference
when the two records are equal as data: the same configuration and the same list of events.
Agreement decides no recovery policy and grants no authority, and nothing here is a digest or a
security claim.

The comparison reads two token streams.  A token is a 64-bit word: a byte is its own value
below 256, `endFrame` (256) ends the configuration and each event, `endRecord` (257) ends the
record, and `pad` (258) follows the end of the shorter record so that both streams have the same
length.  `encode` gives a record's stream, and `streams` pairs the two padded streams.  A
stream is `Complete` when it is the encoding of a record followed by padding, and `Extendable`
when some continuation makes it complete.

A deterministic monitor has a configuration decoder, an event decoder, an initial state for each
configuration, and a step that maps a state and an event to the next state and a result.
`Monitor.interrupt` replays the first events of a record, and `Monitor.resume` continues from any
state.

The host establishes the following facts, which the theorems do not check.

* It holds the reference record independently of the replay that produced the candidate, for the
  correct interruption point, and passes the reference and the candidate to the comparison
  intact.
* It encodes the configuration and each event as bytes with one fixed injective encoding, the
  same for both records, so that equal records mean equal configurations and events.
* The configuration in each record is the valid configuration of the original run, and the replay
  uses the same monitor as the original run: the same decoders, initial state, and step.
* It passes the two streams of `streams` as pairs of tokens in order, one pair per call, from
  the initial state, and it reads the verdict after the last pair. -/

namespace Demos.ATC.Journal

/-- A retained record: the configuration and the ordered events, each an arbitrary list of
bytes. -/
structure Record where
  config : List UInt8
  events : List (List UInt8)
  deriving DecidableEq, Repr

/-- A candidate agrees with the reference when the records are equal as data. -/
def Agree (reference candidate : Record) : Prop := reference = candidate

instance (r c : Record) : Decidable (Agree r c) := inferInstanceAs (Decidable (r = c))

/-! The framing. -/

/-- The token that ends the configuration and each event. -/
def endFrame : UInt64 := 256

/-- The token that ends a record. -/
def endRecord : UInt64 := 257

/-- The token that follows the end of the shorter record. -/
def pad : UInt64 := 258

/-- The tokens of one frame: its bytes, then `endFrame`. -/
def frame (bs : List UInt8) : List UInt64 := bs.map UInt8.toUInt64 ++ [endFrame]

def frames (fs : List (List UInt8)) : List UInt64 := (fs.map frame).flatten

/-- The token stream of a record: the configuration's frame, each event's frame in order, and
`endRecord`. -/
def encode (r : Record) : List UInt64 := frames (r.config :: r.events) ++ [endRecord]

/-- A stream extended by `pad` to the length `n`. -/
def padTo (n : Nat) (w : List UInt64) : List UInt64 := w ++ List.replicate (n - w.length) pad

/-- The pairs of tokens of a comparison: both encodings, the shorter padded to the length of the
longer. -/
def streams (reference candidate : Record) : List (UInt64 × UInt64) :=
  let n := max (encode reference).length (encode candidate).length
  (padTo n (encode reference)).zip (padTo n (encode candidate))

/-- The encoding of a record followed by padding. -/
def Complete (w : List UInt64) : Prop := ∃ r k, w = encode r ++ List.replicate k pad

/-- A prefix of a complete stream. -/
def Extendable (w : List UInt64) : Prop := ∃ q, Complete (w ++ q)

/-- The position of a prefix of a complete stream: 0 before any token, 3 after `endRecord`, 1
after the end of a frame, and 2 inside a frame. -/
def prefixPhase (w : List UInt64) : UInt64 :=
  if w = [] then 0
  else if endRecord ∈ w then 3
  else if w.getLast? = some endFrame then 1
  else 2

/-! Deterministic monitors. -/

/-- A deterministic monitor with configurations `κ`, states `σ`, events `ε`, and results `ρ`. -/
structure Monitor (κ σ ε ρ : Type) where
  configure : List UInt8 → κ
  decode : List UInt8 → ε
  start : κ → σ
  step : κ → σ → ε → σ × ρ

variable {κ σ ε ρ : Type}

/-- The state and the results after the events, from the state `s`. -/
def Monitor.resume (m : Monitor κ σ ε ρ) (c : κ) : σ → List (List UInt8) → σ × List ρ
  | s, [] => (s, [])
  | s, e :: es =>
    let p := m.step c s (m.decode e)
    let q := m.resume c p.1 es
    (q.1, p.2 :: q.2)

/-- The state after each event, from the state `s`. -/
def Monitor.trace (m : Monitor κ σ ε ρ) (c : κ) : σ → List (List UInt8) → List σ
  | _, [] => []
  | s, e :: es =>
    let s' := (m.step c s (m.decode e)).1
    s' :: m.trace c s' es

/-- The replay of the first `n` events of a record from its configuration's initial state. -/
def Monitor.interrupt (m : Monitor κ σ ε ρ) (r : Record) (n : Nat) : σ × List ρ :=
  m.resume (m.configure r.config) (m.start (m.configure r.config)) (r.events.take n)

/-- The replay of a whole record. -/
def Monitor.replay (m : Monitor κ σ ε ρ) (r : Record) : σ × List ρ :=
  m.resume (m.configure r.config) (m.start (m.configure r.config)) r.events

/-- A relation on states that the step respects: related states give equal results and related
next states for every event. -/
def Monitor.Respects (m : Monitor κ σ ε ρ) (c : κ) (R : σ → σ → Prop) : Prop :=
  ∀ s₁ s₂ e, R s₁ s₂ →
    R (m.step c s₁ e).1 (m.step c s₂ e).1 ∧ (m.step c s₁ e).2 = (m.step c s₂ e).2

end Demos.ATC.Journal
