module

public import Demos.ATC.Transition

@[expose] public section

namespace Demos.ATC.Stream

def pack (s : State) : UInt64 :=
  (if s.approved then 1 else 0) + (if s.passed then 2 else 0) +
  (if s.readbackDue then 4 else 0) + (if s.issued then 8 else 0) +
  (if s.clear then 16 else 0) + (if s.reported then 32 else 0) +
  (if s.reserved then 64 else 0) + (if s.gap then 128 else 0)

/-- A word with bits above the eight flags records a gap. -/
def unpack (x : UInt64) : State :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0,
   x &&& 16 != 0, x &&& 32 != 0, x &&& 64 != 0, 128 ≤ x⟩

theorem pack_spec (s : State) : unpack (pack s) = s ∧ pack s ≤ 255 := by
  have all : ∀ a b c d e f g h : Bool,
      let t : State := ⟨a, b, c, d, e, f, g, h⟩
      unpack (pack t) = t ∧ pack t ≤ 255 := by decide +kernel
  exact all _ _ _ _ _ _ _ _

def transition (site active : UInt64) (plan : Fields) (state op condition : UInt64)
    (fields : Fields) : UInt64 × UInt64 :=
  let out := advance site active plan (unpack state) op condition fields
  (pack out.1, out.2)

structure Message where
  op : UInt64
  condition : UInt64
  fields : Fields
  deriving Repr

def Message.input (m : Message) : Input := decode m.op m.condition m.fields

def process (site active : UInt64) (p : Fields) (state : UInt64) (m : Message) : UInt64 × UInt64 :=
  transition site active p state m.op m.condition m.fields

theorem process_eq {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (s : State) (m : Message) :
    process site active p (pack s) m =
      let out := step a p.plan s m.input
      (pack out.1, reply out.2) := by
  unfold process transition
  rw [(pack_spec s).1, advance_eq table]
  rfl

theorem bad_state {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (x : UInt64) (bad : 255 < x) (m : Message) :
    (process site active p x m).2 ≠ 1 ∧ (unpack (process site active p x m).1).gap = true := by
  have gap : (unpack x).gap = true := by
    change decide (128 ≤ x) = true
    exact decide_eq_true (UInt64.le_trans (by decide : 128 ≤ 255) (UInt64.le_of_lt bad))
  unfold process transition
  rw [advance_eq table]
  simp only [encode, (pack_spec _).1]
  change (reply (step a p.plan (unpack x) m.input).2 ≠ 1 ∧
    (step a p.plan (unpack x) m.input).1.gap = true)
  cases m.input with
  | observe o => cases o <;> simp [step, update, gap, reply]
  | propose c => by_cases v : p.plan.Valid a <;> simp [step, check, v, gap, reply, code]

def trace {σ α β : Type} (f : σ → α → σ × β) (s : σ) : List α → σ × List β
  | [] => (s, [])
  | x :: xs =>
    let out := f s x
    let later := trace f out.1 xs
    (later.1, out.2 :: later.2)

theorem trace_state {σ α β : Type} (f : σ → α → σ × β) (s : σ) (xs : List α) :
    (trace f s xs).1 = xs.foldl (fun t x => (f t x).1) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- The state after the last message and every response, including the
zero response to each observation, agree with the typed checker. -/
theorem trace_eq {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (s : State) (ms : List Message) :
    trace (process site active p) (pack s) ms =
      let out := trace (step a p.plan) s (ms.map Message.input)
      (pack out.1, out.2.map reply) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [trace, List.map_cons, process_eq table, ih]

theorem stream_sound {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (ms : List Message) :
    let out := trace (process site active p) 0 ms
    let inputs := ms.map Message.input
    let h := journal a p.plan inputs
    Safe a p.plan h ∧ out.1 = pack (replay p.plan h) ∧
      Represents p.plan h (unpack out.1) ∧
      out.2 = (trace (step a p.plan) initial inputs).2.map reply := by
  have zero : (0 : UInt64) = pack initial := rfl
  dsimp only
  rw [zero, trace_eq table]
  obtain ⟨safe, eq⟩ := run_sound a p.plan (ms.map Message.input)
  unfold run at eq
  simpa only [trace_state, eq, (pack_spec _).1, true_and, and_true] using
    And.intro safe (replay_represents p.plan (journal a p.plan (ms.map Message.input)))

theorem next_accepted {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (ms : List Message) (m : Message)
    (cmd : Action) (proposal : m.input = .propose cmd) :
    let state := (trace (process site active p) 0 ms).1
    (process site active p state m).2 = 1 ↔
      Policy.Allows a p.plan (journal a p.plan (ms.map Message.input)) cmd := by
  intro state
  have rep := (stream_sound table ms).2.2.1
  unfold process transition
  rw [advance_eq table]
  change reply (step a p.plan (unpack state) m.input).2 = reply (some .accept) ↔ _
  rw [proposal, reply_injective]
  simp only [step, Option.some.injEq]
  exact check_iff rep a cmd

end Demos.ATC.Stream
