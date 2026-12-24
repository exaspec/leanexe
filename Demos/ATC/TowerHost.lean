module

public import Demos.ATC.TowerWords
public import Demos.ATC.IssuedHost

@[expose] public section

/-! The host of the tower words: decoders, the word functions on valid words as the checker's
steps, and the host's tables. -/

namespace Demos.ATC.Tower

open Issued (Fact factOf tagOf Binding runwayOf runwayOf_inj Visit)

@[simp] theorem flag_zero : flag 0 = false := rfl
@[simp] theorem flag_one : flag 1 = true := rfl
@[simp] theorem isFlag_zero : isFlag 0 = true := rfl
@[simp] theorem isFlag_one : isFlag 1 = true := rfl
@[simp] theorem flag_bit (b : Bool) : flag (bit b) = b := by cases b <;> rfl
@[simp] theorem isFlag_bit (b : Bool) : isFlag (bit b) = true := by cases b <;> rfl

theorem flag_cases {w : UInt64} (h : isFlag w = true) : w = 0 ∨ w = 1 := by
  have n := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  simp only [UInt64.reduceToNat] at n
  have : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases this with e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (UInt64.toNat_inj.mp e)

theorem bit_flag {w : UInt64} (h : isFlag w = true) : bit (flag w) = w := by
  rcases flag_cases h with rfl | rfl <;> rfl

theorem decode_encode (s : SlotB) : decode (encode s) = s := by
  obtain ⟨⟨a, b, c, d, e, f, g, i⟩, j, k, l, m, n, o, p, q, r, t, u, x, y⟩ := s
  simp [decode, encode]

theorem valid_encode (s : SlotB) : slotValid (encode s) = true := by
  simp [slotValid, encode]

theorem encode_decode {w : SlotWords} (ok : slotValid w = true) : encode (decode w) = w := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, r, t, u, x, y⟩ := w
  simp only [slotValid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hi⟩, hj⟩, hk⟩, hl⟩, hm⟩, hn⟩, hp⟩,
    hq⟩, hr⟩, ht⟩, hu⟩, hx⟩, hy⟩ := ok
  simp [encode, decode, bit_flag, ha, hb, hc, hd, he, hf, hg, hi, hj, hk, hl, hm, hn, hp, hq, hr, ht,
    hu, hx, hy]

/-- The checker's slot of a decoded slot. -/
def ofB (s : SlotB) : Slot :=
  ⟨s.duty, s.occupying, s.seen, s.located, s.responsible, s.transferred, ⟨s.controller.toNat⟩,
    s.uncertain, s.contested, s.judged, s.freshLocated, s.freshResponsible, s.known, s.granted⟩

/-- The zero words of a slot that the host has not stored. -/
def zeroSlot : SlotWords := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem ofB_zero : ofB (decode zeroSlot) = {} := rfl

theorem zero_valid : slotValid zeroSlot = true := rfl

/-- The position of a word. -/
def position (p : UInt64) : Position := ⟨p.toNat⟩

theorem position_beq (a c : UInt64) : (position a == position c) = (a == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp [position, UInt64.toNat_inj]

theorem controlsB_spec (s : SlotB) (b : Binding) (p : UInt64) :
    (ofB s).controls b.visit (position p) = controlsB s b.issuer p := by
  unfold Slot.controls Slot.holder controlsB holderB ofB
  cases s.transferred <;> cases s.uncertain <;> simp [Binding.visit] <;>
    exact position_beq _ _

theorem conflictedB_spec (s : SlotB) : (ofB s).conflicted = conflictedB s := rfl

theorem relevantB_spec (s : SlotB) : (ofB s).relevant = relevantB s := rfl

/-- The word of a control-transfer outcome. -/
def transferWord : Transfer → UInt64
  | .effective => 0
  | .uncertain => 1
  | .declined => 2

/-- A host command: a tower event whose movements are the visits of bindings and whose positions
are words. -/
inductive Command where
  | move (b : Binding) (f : Fact)
  | service (s : Service)
  | condition (c : UInt64)
  | note (b : Binding) (n : Note)
  | scan
  | located (b : Binding)
  | responsible (b : Binding) (p : UInt64)
  | contradiction (b : Binding)
  | transfer (b : Binding) (p : UInt64) (d : Transfer)
  | resolved (b : Binding)
  | reconcile (m : List Binding)
  | request (b : Binding)
  | grant (b : Binding)
  | release (b : Binding)
  deriving DecidableEq, Repr

/-- The tower event of a command. -/
def Command.event : Command → Event UInt64
  | .move b f => .move ⟨b.visit, f⟩
  | .service s => .service s
  | .condition c => .condition c
  | .note b n => .note b.visit n
  | .scan => .scan
  | .located b => .located b.visit
  | .responsible b p => .responsible b.visit (position p)
  | .contradiction b => .contradiction b.visit
  | .transfer b p d => .transfer b.visit (position p) d
  | .resolved b => .resolved b.visit
  | .reconcile m => .reconcile (m.map Binding.visit)
  | .request b => .request b.visit
  | .grant b => .grant b.visit
  | .release b => .release b.visit

/-- The event tag of a command. -/
def Command.tag : Command → UInt64
  | .move _ f => tagOf f
  | .service .closed => 11
  | .service .lost => 12
  | .service .restored => 13
  | .condition _ => 14
  | .note _ _ => 15
  | .scan => 16
  | .located _ => 17
  | .responsible _ _ => 18
  | .contradiction _ => 19
  | .transfer _ _ _ => 20
  | .resolved _ => 21
  | .reconcile _ => 22
  | .request _ => 23
  | .grant _ => 24
  | .release _ => 25

/-- The position word of a command, 0 when it has none. -/
def Command.pos : Command → UInt64
  | .responsible _ p => p
  | .transfer _ p _ => p
  | _ => 0

/-- The word `x` of a command for the slot of a binding. -/
def Command.x (b : Binding) : Command → UInt64
  | .transfer _ _ d => transferWord d
  | .reconcile m => bit (m.contains b)
  | _ => 0

/-- The binding that a command carries, if any: every command but a transition, a condition
change, a scan, and a reconciliation carries one. -/
def Command.target? : Command → Option Binding
  | .move b _ => some b
  | .note b _ => some b
  | .located b => some b
  | .responsible b _ => some b
  | .contradiction b => some b
  | .transfer b _ _ => some b
  | .resolved b => some b
  | .request b => some b
  | .grant b => some b
  | .release b => some b
  | _ => none

/-- The command changes the binding's slot: a transition, a condition change, or a
reconciliation touches every slot, and a command that carries a binding, other than a proposed
grant, touches that binding's slot.  The host calls `slot` on the touched slots that it stores
after the command. -/
def Command.Touches (c : Command) (b : Binding) : Prop :=
  match c with
  | .service _ | .condition _ | .reconcile _ => True
  | .scan | .request _ => False
  | .move b' _ | .note b' _ | .located b' | .responsible b' _ | .contradiction b'
  | .transfer b' _ _ | .resolved b' | .grant b' | .release b' => b' = b

instance (c : Command) (b : Binding) : Decidable (c.Touches b) := by
  cases c <;> unfold Command.Touches <;> infer_instance

theorem visit_ne {b b' : Binding} (ne : b' ≠ b) : b'.visit ≠ b.visit :=
  fun eq => ne (Binding.visit_inj.mp eq)

theorem contains_visit (m : List Binding) (b : Binding) :
    (m.map Binding.visit).contains b.visit = m.contains b := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨b', mem, eq⟩
    rw [← Binding.visit_inj.mp eq]
    exact mem
  · exact fun mem => ⟨b, mem, rfl⟩

theorem stepB_move (on : Bool) (iss : UInt64) (s : SlotB) (f : Fact) (p x : UInt64) :
    stepB on iss s (tagOf f) p x =
      { s with
        duty := if on || f == .issued || f == .entered then Issued.next s.duty f else s.duty,
        occupying := if f == .entered then true else if f == .clear then false
          else s.occupying,
        seen := true, located := false, known := s.known || f == .issued } := by
  cases f <;> rfl

theorem stepB_service (on : Bool) (iss : UInt64) (s : SlotB) (t : Service) (p x : UInt64) :
    stepB on iss s (Command.service t).tag p x =
      { s with duty := dropProgress s.duty, located := false, responsible := false } := by
  cases t <;> rfl

theorem stepB_14 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 14 p x = { s with located := false, responsible := false } := rfl

theorem stepB_15 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 15 p x = { s with seen := true, located := false } := rfl

theorem stepB_17 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 17 p x =
      { s with seen := true, located := on, freshLocated := s.freshLocated || s.judged } := rfl

theorem stepB_18 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 18 p x =
      if controlsB s iss p then
        { s with seen := true, responsible := s.responsible || on,
                 freshResponsible := s.freshResponsible || s.judged }
      else
        { s with seen := true, contested := true, judged := false, freshLocated := false,
                 freshResponsible := false } := rfl

theorem stepB_19 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 19 p x =
      { s with seen := true, contested := true, judged := false, freshLocated := false,
               freshResponsible := false } := rfl

theorem stepB_20 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 20 p x =
      { s with seen := true, responsible := false, uncertain := x == 1,
               transferred := s.transferred || x == 0,
               controller := if x == 0 then p else s.controller } := rfl

theorem stepB_21 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 21 p x = { s with seen := true, judged := s.judged || s.contested } := rfl

theorem stepB_22 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 22 p x = { s with known := x == 1 } := rfl

theorem stepB_24 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 24 p x = { s with granted := true } := rfl

theorem stepB_25 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 25 p x = { s with granted := false } := rfl

theorem stepB_16 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 16 p x = s := rfl

theorem stepB_23 (on : Bool) (iss : UInt64) (s : SlotB) (p x : UInt64) :
    stepB on iss s 23 p x = s := rfl

/-- `stepB` reads the position word only for a responsibility and a transfer, and the word `x`
only for a transfer and a reconciliation. -/
theorem stepB_params (on : Bool) (iss : UInt64) (s : SlotB) (c : Command) (b : Binding)
    {p x : UInt64} (hp : c.tag = 18 ∨ c.tag = 20 → c.pos = p)
    (hx : c.tag = 20 ∨ c.tag = 22 → c.x b = x) :
    stepB on iss s c.tag p x = stepB on iss s c.tag c.pos (c.x b) := by
  cases c with
  | move b' f => simp only [Command.tag]; rw [stepB_move, stepB_move]
  | service t => rw [stepB_service, stepB_service]
  | condition _ => simp only [Command.tag]; rw [stepB_14, stepB_14]
  | note _ _ => simp only [Command.tag]; rw [stepB_15, stepB_15]
  | scan => simp only [Command.tag]; rw [stepB_16, stepB_16]
  | located _ => simp only [Command.tag]; rw [stepB_17, stepB_17]
  | responsible _ _ =>
    rw [← hp (.inl rfl)]
    simp only [Command.tag]
    rw [stepB_18, stepB_18]
  | contradiction _ => simp only [Command.tag]; rw [stepB_19, stepB_19]
  | transfer _ _ _ => rw [← hp (.inr rfl), ← hx (.inl rfl)]
  | resolved _ => simp only [Command.tag]; rw [stepB_21, stepB_21]
  | reconcile _ =>
    rw [← hx (.inr rfl)]
    simp only [Command.tag]
    rw [stepB_22, stepB_22]
  | request _ => simp only [Command.tag]; rw [stepB_23, stepB_23]
  | grant _ => simp only [Command.tag]; rw [stepB_24, stepB_24]
  | release _ => simp only [Command.tag]; rw [stepB_25, stepB_25]

/-- Every command steps every slot as the checker does: through `stepB` when it touches the
slot, and not at all otherwise. -/
theorem step_command (on : Bool) (b : Binding) (s : SlotB) (c : Command) :
    (ofB s).step on b.visit c.event =
      if c.Touches b then ofB (stepB on b.issuer s c.tag c.pos (c.x b)) else ofB s := by
  have other : ∀ {b' : Binding}, b' ≠ b → b'.visit ≠ b.visit := visit_ne
  cases c with
  | move b' f =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_move, Slot.step, ↓reduceIte]
      cases f <;> rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | service t =>
    simp only [Command.Touches, ↓reduceIte]
    simp only [Command.event, stepB_service, Slot.step]
    rfl
  | condition c =>
    simp only [Command.Touches, ↓reduceIte]
    simp only [Command.event, Command.tag, stepB_14, Slot.step]
    rfl
  | scan =>
    simp only [Command.Touches, ↓reduceIte]
    rfl
  | request b' =>
    simp only [Command.Touches, ↓reduceIte]
    rfl
  | reconcile m =>
    simp only [Command.Touches, ↓reduceIte]
    simp only [Command.event, Command.tag, Command.x, stepB_22, Slot.step, contains_visit]
    cases m.contains b <;> rfl
  | note b' n =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_15, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | located b' =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_17, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | responsible b' q =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, Command.pos, stepB_18, Slot.step, ↓reduceIte]
      rw [controlsB_spec]
      split <;> rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | contradiction b' =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_19, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | transfer b' q d =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, Command.pos, Command.x, stepB_20, Slot.step,
        ↓reduceIte]
      cases d <;> rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | resolved b' =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_21, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | grant b' =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_24, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]
  | release b' =>
    by_cases same : b' = b
    · subst same
      simp only [Command.Touches, ↓reduceIte]
      simp only [Command.event, Command.tag, stepB_25, Slot.step, ↓reduceIte]
      rfl
    · simp only [Command.Touches, same, ↓reduceIte]
      simp only [Command.event, Slot.step, other same, ↓reduceIte]

/-! The host's tables. -/

def modeWord : Mode → UInt64
  | .closed => 0
  | .lost => 1
  | .on => 2

/-- The words that the host stores: the mode, the recovered flag, every binding's slot, and the
list of bindings whose slots it stored.  A binding without a stored slot has zero words. -/
structure Host where
  mode : UInt64
  recovered : UInt64
  slots : Binding → SlotWords
  keys : List Binding

def Host.empty : Host := ⟨0, 0, fun _ => zeroSlot, []⟩

/-- The slot words of the binding that a command carries, zero words for other commands. -/
def Host.named (H : Host) (c : Command) : SlotWords :=
  match c.target? with
  | some b => H.slots b
  | none => zeroSlot

def Command.issuer (c : Command) : UInt64 :=
  match c.target? with
  | some b => b.issuer
  | none => 0

/-- The word `x` of a command for its `period` call. -/
def Command.xPeriod : Command → UInt64
  | .transfer _ _ d => transferWord d
  | _ => 0

/-- The bindings of a list that the host has not stored, each once, in the order of their first
appearance. -/
def Host.fresh (H : Host) (l : List Binding) : List Binding :=
  (l.filter fun b => !H.keys.contains b).eraseDups

/-- The test of a reconciliation: `account` over the stored bindings and the listed ones that are
not stored, from 1. -/
def Host.ok (H : Host) (m : List Binding) : UInt64 :=
  (H.keys ++ H.fresh m).foldl (fun acc b => (account 0 acc (H.slots b) (bit (m.contains b))).2) 1

def Command.okOf (H : Host) : Command → UInt64
  | .reconcile m => H.ok m
  | _ => 0

/-- The bindings that a command adds to the stored list. -/
def Command.newKeys : Command → List Binding
  | .reconcile m => m
  | .scan | .request _ => []
  | c => c.target?.toList

/-- The host's calls for one command, with identity word 0: `period` with the named slot and,
for a reconciliation, its test; then `slot` on every slot that the command touches. -/
def Host.apply (H : Host) (c : Command) : Host :=
  let per := period 0 H.mode H.recovered c.tag (H.named c) c.issuer c.pos c.xPeriod (c.okOf H)
  { mode := per.mode, recovered := per.recovered,
    slots := fun b => if c.Touches b then
      (slot 0 (bit (H.mode == 2)) b.issuer (H.slots b) c.tag c.pos (c.x b)).words
      else H.slots b,
    keys := H.keys ++ H.fresh c.newKeys }

/-- The test of a proposed grant: `survey` over the stored bindings from zeros. -/
def Host.surveyFold (H : Host) (r : Binding) : UInt64 × UInt64 × UInt64 :=
  H.keys.foldl (fun acc k =>
    let x := survey 0 acc.1 acc.2.1 acc.2.2 (H.slots k) k.airport k.strip r.airport r.strip
    (x.disputed, x.occupied, x.held)) (0, 0, 0)

def Host.answer (H : Host) (r : Binding) : ReplyWords :=
  let x := H.surveyFold r
  reply 0 H.mode H.recovered x.1 x.2.1 x.2.2

/-- The host's words represent the checker's run of the history: valid slot words that decode to
the checker's slots, the mode and recovered words, and a stored binding for every slot that
differs from the empty slot. -/
structure Host.Represents (H : Host) (h : List (Event UInt64)) : Prop where
  valid : ∀ b, slotValid (H.slots b) = true
  slots : ∀ b, ofB (decode (H.slots b)) = (run h).slots b.visit
  mode : H.mode = modeWord (run h).mode
  recovered : H.recovered = bit (run h).recovered
  covered : ∀ v, (run h).slots v ≠ {} → ∃ b ∈ H.keys, b.visit = v

theorem represents_empty : Host.empty.Represents [] :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ n => absurd rfl n⟩

/-! Replies on valid words. -/

theorem tagOf_le' (f : Fact) : tagOf f ≤ 10 := by cases f <;> decide

theorem Command.tag_le (c : Command) : c.tag ≤ 25 := by
  cases c with
  | move b f => exact UInt64.le_trans (tagOf_le' f) (by decide)
  | service t => cases t <;> decide
  | _ => simp only [Command.tag]; decide

theorem Command.params (c : Command) (b : Binding) :
    paramsValid c.tag (c.x b) = true ∧ flagParamValid c.tag (c.x b) = true := by
  cases c with
  | move b' f =>
    have : tagOf f ≠ 20 ∧ tagOf f ≠ 22 := by cases f <;> decide
    simp [paramsValid, flagParamValid, Command.tag, this.1, this.2]
  | service t => cases t <;> simp [paramsValid, flagParamValid, Command.tag, Command.x]
  | transfer b' q d => cases d <;> simp [paramsValid, flagParamValid, Command.tag, Command.x,
      transferWord]
  | reconcile m =>
    have le : bit (m.contains b) ≤ 2 := by unfold bit; split <;> decide
    simp only [paramsValid, flagParamValid, Command.tag, Command.x, isFlag_bit, le,
      decide_true, Bool.or_true]
    decide
  | _ => simp [paramsValid, flagParamValid, Command.tag, Command.x]

theorem Command.paramsPeriod (c : Command) : paramsValid c.tag c.xPeriod = true := by
  cases c with
  | move b' f =>
    have : tagOf f ≠ 20 := by cases f <;> decide
    simp [paramsValid, Command.tag, this]
  | service t => cases t <;> simp [paramsValid, Command.tag, Command.xPeriod]
  | transfer b' q d => cases d <;> simp [paramsValid, Command.tag, Command.xPeriod,
      transferWord]
  | _ => simp [paramsValid, Command.tag, Command.xPeriod]

theorem slot_reply (id : UInt64) {on : Bool} (iss : UInt64) {w : SlotWords}
    (ok : slotValid w = true) (c : Command) (b : Binding) :
    slot id (bit on) iss w c.tag c.pos (c.x b) =
      ⟨id, 0, encode (stepB on iss (decode w) c.tag c.pos (c.x b))⟩ := by
  obtain ⟨p1, p2⟩ := c.params b
  have le := c.tag_le
  simp [slot, ok, p1, p2, le]

theorem named_valid {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : Command) :
    slotValid (H.named c) = true := by
  unfold Host.named
  split
  · exact rep.valid _
  · exact zero_valid

/-- On a book whose slot for the named movement is the decoded words, the checker's
invalidation is the word test. -/
theorem invalidatesB_book (bk : Book UInt64) (s : SlotB) (c : Command) (b : Binding)
    (t : c.target? = some b) (slot : bk.slots b.visit = ofB s) :
    bk.invalidates c.event = invalidatesB s b.issuer c.tag c.pos := by
  have known : (bk.slots b.visit).known = s.known := by rw [slot]; rfl
  cases c with
  | move b' f =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    have : tagOf f ≤ 10 := tagOf_le' f
    simp only [Book.invalidates, Command.event, Command.tag, invalidatesB, this, ↓reduceIte,
      Issued.factOf_tagOf, known, towerFactB]
  | note b' n => rfl
  | located b' =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, known]
    rfl
  | resolved b' =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, known]
    rfl
  | responsible b' q =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, Command.tag, Command.pos]
    rw [slot, controlsB_spec]
    rfl
  | contradiction b' => rfl
  | transfer b' q d => rfl
  | request b' => rfl
  | grant b' => rfl
  | release b' => rfl
  | _ => simp [Command.target?] at t

/-- The word test reads the position word only for a responsibility. -/
theorem invalidatesB_pos (s : SlotB) (iss : UInt64) {tag : UInt64} (p p' : UInt64)
    (ne : tag ≠ 18) : invalidatesB s iss tag p = invalidatesB s iss tag p' := by
  unfold invalidatesB
  simp only [ne, ↓reduceIte]

/-- The checker's invalidation of the named slot is the word test on its words. -/
theorem invalidates_words {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (c : Command) (b : Binding) (t : c.target? = some b) :
    (run h).invalidates c.event = invalidatesB (decode (H.slots b)) b.issuer c.tag c.pos := by
  have slot := rep.slots b
  have known : ((run h).slots b.visit).known = (decode (H.slots b)).known := by
    rw [← slot]
    rfl
  cases c with
  | move b' f =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    have : tagOf f ≤ 10 := tagOf_le' f
    simp only [Book.invalidates, Command.event, Command.tag, invalidatesB, this, ↓reduceIte,
      Issued.factOf_tagOf, known, towerFactB]
  | note b' n => rfl
  | located b' =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, known]
    rfl
  | resolved b' =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, known]
    rfl
  | responsible b' q =>
    simp only [Command.target?, Option.some.injEq] at t
    subst t
    simp only [Book.invalidates, Command.event, Command.tag, Command.pos]
    rw [← slot, controlsB_spec]
    rfl
  | contradiction b' => rfl
  | transfer b' q d => rfl
  | request b' => rfl
  | grant b' => rfl
  | release b' => rfl
  | _ => simp [Command.target?] at t

/-! The reconciliation's test. -/

theorem account_step (a : Bool) {w : SlotWords} (ok : slotValid w = true) (listed : Bool) :
    (account 0 (bit a) w (bit listed)).2 =
      bit (a && (if listed then readyB (decode w) else !relevantB (decode w))) := by
  have le : bit a ≤ 1 := by cases a <;> decide
  simp [account, ok, le]

theorem account_fold (slots : Binding → SlotWords) (valid : ∀ b, slotValid (slots b) = true)
    (listed : Binding → Bool) (l : List Binding) (a : Bool) :
    l.foldl (fun acc b => (account 0 acc (slots b) (bit (listed b))).2) (bit a) =
      bit (a && l.all fun b =>
        if listed b then readyB (decode (slots b)) else !relevantB (decode (slots b))) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, account_step a (valid x), ih, List.all_cons, Bool.and_assoc]

theorem mem_keys_fresh {H : Host} {l : List Binding} {b : Binding} (mem : b ∈ l) :
    b ∈ H.keys ++ H.fresh l := by
  by_cases k : b ∈ H.keys
  · exact List.mem_append_left _ k
  · exact List.mem_append_right _
      (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨mem, by simpa using k⟩))

theorem relevant_slot_ne {s : Slot} (r : s.relevant = true) : s ≠ {} := by
  rintro rfl
  simp [Slot.relevant, Issued.Flags.unresolved] at r

theorem ok_spec {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (m : List Binding) :
    H.ok m = bit ((run h).covers (m.map Binding.visit) && (run h).ready (m.map Binding.visit)) := by
  have book := run_represents h
  unfold Host.ok
  rw [show (1 : UInt64) = bit true from rfl, account_fold H.slots rep.valid (m.contains ·),
    Bool.true_and]
  congr 1
  have slotEq : ∀ b, ofB (decode (H.slots b)) = (run h).slots b.visit := rep.slots
  have ready : ∀ b, readyB (decode (H.slots b)) = (((run h).slots b.visit).located &&
      ((run h).slots b.visit).responsible && !((run h).slots b.visit).conflicted) := by
    intro b
    rw [← slotEq]
    rfl
  have relevant : ∀ b, relevantB (decode (H.slots b)) = ((run h).slots b.visit).relevant := by
    intro b
    rw [← slotEq]
    rfl
  simp only [ready, relevant]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, Book.covers, Book.ready, List.all_map,
    Function.comp_def, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · intro all
    refine ⟨fun v _ => ?_, fun b mem => ?_⟩
    · by_cases r : ((run h).slots v).relevant = true
      · obtain ⟨k, km, rfl⟩ := rep.covered _ (relevant_slot_ne r)
        have pk := all k (List.mem_append_left _ km)
        by_cases mk : k ∈ m
        · exact .inr (List.mem_map.mpr ⟨k, mk, rfl⟩)
        · simp only [mk, ↓reduceIte, Bool.not_eq_true'] at pk
          rw [pk] at r
          cases r
      · exact .inl (by simpa using r)
    · have pb := all b (mem_keys_fresh mem)
      simp only [mem, ↓reduceIte, Bool.and_eq_true] at pb
      simpa using pb
  · rintro ⟨cov, rd⟩ x _
    by_cases mx : x ∈ m
    · simp only [mx, ↓reduceIte]
      have := rd x mx
      simpa using this
    · simp only [mx, ↓reduceIte, Bool.not_eq_true']
      cases r : ((run h).slots x.visit).relevant
      · rfl
      · have seen := seen_of_relevant book ((relevant_iff book x.visit).mp r)
        rcases cov x.visit seen with n | inm
        · rw [r] at n
          cases n
        · obtain ⟨y, ym, eq⟩ := List.mem_map.mp inm
          rw [Binding.visit_inj.mp eq] at ym
          exact absurd ym mx

/-! The service mode and the recovered flag. -/

theorem modeWord_le (m : Mode) : modeWord m ≤ 2 := by cases m <;> decide

theorem on_word (m : Mode) : (modeWord m == 2) = (m == .on) := by cases m <;> rfl

theorem period_reply {mode recovered : UInt64} (okm : mode ≤ 2) (okr : isFlag recovered = true)
    {w : SlotWords} (okw : slotValid w = true) (c : Command) (iss : UInt64) {ok : UInt64}
    (oko : isFlag ok = true) :
    period 0 mode recovered c.tag w iss c.pos c.xPeriod ok =
      if c.tag = 11 then ⟨0, 0, 0, 0⟩
      else if c.tag = 12 then ⟨0, 0, 1, 0⟩
      else if c.tag = 13 then ⟨0, 0, 2, 0⟩
      else if c.tag = 22 then ⟨0, 0, mode, bit (mode == 2 && flag ok)⟩
      else ⟨0, 0, mode, bit (flag recovered && !invalidatesB (decode w) iss c.tag c.pos)⟩ := by
  have le := c.tag_le
  have pv := c.paramsPeriod
  simp [period, okm, okr, okw, pv, oko, le]

/-! The host's step. -/

theorem okOf_flag {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : Command) :
    isFlag (c.okOf H) = true := by
  cases c with
  | reconcile m => rw [Command.okOf, ok_spec rep]; exact isFlag_bit _
  | _ => rfl

theorem tag_ne_of_le {t : UInt64} (le : t ≤ 10) : t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 22 := by
  have n := UInt64.le_iff_toNat_le.mp le
  simp only [UInt64.reduceToNat] at n
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg UInt64.toNat e; simp only [UInt64.reduceToNat] at this; omega)

/-- A command other than a transition or a reconciliation. -/
def Command.Plain : Command → Prop
  | .service _ | .reconcile _ => False
  | _ => True

theorem Command.plain_tag {c : Command} (pl : c.Plain) :
    c.tag ≠ 11 ∧ c.tag ≠ 12 ∧ c.tag ≠ 13 ∧ c.tag ≠ 22 := by
  cases c with
  | move b f => exact tag_ne_of_le (tagOf_le' f)
  | service t => exact pl.elim
  | reconcile m => exact pl.elim
  | _ => simp only [Command.tag]; decide

theorem period_plain {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) {c : Command}
    (pl : c.Plain) : (H.apply c).mode = H.mode ∧ (H.apply c).recovered =
      bit (flag H.recovered && !invalidatesB (decode (H.named c)) c.issuer c.tag c.pos) := by
  have okm : H.mode ≤ 2 := by rw [rep.mode]; exact modeWord_le _
  have okr : isFlag H.recovered = true := by rw [rep.recovered]; exact isFlag_bit _
  have pr := period_reply okm okr (named_valid rep c) c c.issuer (okOf_flag rep c)
  obtain ⟨t1, t2, t3, t4⟩ := c.plain_tag pl
  refine ⟨?_, ?_⟩ <;> simp only [Host.apply, pr, t1, t2, t3, t4, ↓reduceIte]

theorem period_spec {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : Command) :
    (H.apply c).mode = modeWord ((run h).step c.event).mode ∧
      (H.apply c).recovered = bit ((run h).step c.event).recovered := by
  have okm : H.mode ≤ 2 := by rw [rep.mode]; exact modeWord_le _
  have okr : isFlag H.recovered = true := by rw [rep.recovered]; exact isFlag_bit _
  have recw : flag H.recovered = (run h).recovered := by rw [rep.recovered, flag_bit]
  have plain : ∀ {c : Command}, c.Plain → (∀ x, c.event ≠ .request x) →
      (run h).invalidates c.event =
        invalidatesB (decode (H.named c)) c.issuer c.tag c.pos →
      (H.apply c).mode = modeWord ((run h).step c.event).mode ∧
        (H.apply c).recovered = bit ((run h).step c.event).recovered := by
    intro c pl nr inv
    obtain ⟨pm, pr⟩ := period_plain rep pl
    rw [pm, pr, recw, ← inv]
    have step : ((run h).step c.event).mode = (run h).mode ∧
        ((run h).step c.event).recovered = ((run h).recovered && !(run h).invalidates c.event) := by
      cases c with
      | service t => exact pl.elim
      | reconcile m => exact pl.elim
      | request b => exact absurd rfl (nr b.visit)
      | _ => exact ⟨rfl, rfl⟩
    rw [step.1, step.2]
    exact ⟨rep.mode, rfl⟩
  have named : ∀ {c : Command} {b : Binding}, c.target? = some b →
      H.named c = H.slots b ∧ c.issuer = b.issuer := by
    intro c b t
    simp [Host.named, Command.issuer, t]
  have target : ∀ {c : Command} {b : Binding}, c.target? = some b → c.Plain →
      (∀ x, c.event ≠ .request x) →
      (H.apply c).mode = modeWord ((run h).step c.event).mode ∧
        (H.apply c).recovered = bit ((run h).step c.event).recovered := by
    intro c b t pl nr
    obtain ⟨n, i⟩ := named t
    refine plain pl nr ?_
    rw [n, i]
    exact invalidates_words rep c b t
  cases c with
  | service t =>
    have pr := period_reply okm okr (named_valid rep (.service t)) (.service t)
      (Command.service t).issuer (okOf_flag rep (.service t))
    simp only [Host.apply, pr]
    cases t <;> simp [Command.tag, Command.event, Book.step, modeWord, bit]
  | reconcile m =>
    have pr := period_reply okm okr (named_valid rep (.reconcile m)) (.reconcile m)
      (Command.reconcile m).issuer (okOf_flag rep (.reconcile m))
    have on : (H.mode == 2) = (run h).on := by rw [rep.mode, on_word]; rfl
    simp only [Host.apply, pr]
    have t : (Command.reconcile m).tag = 22 := rfl
    simp only [t, show ((22 : UInt64) = 11) = False by decide,
      show ((22 : UInt64) = 12) = False by decide, show ((22 : UInt64) = 13) = False by decide,
      ↓reduceIte, Command.okOf, ok_spec rep, flag_bit, on, Command.event, Book.step]
    exact ⟨rep.mode, by rw [Bool.and_assoc]⟩
  | request b =>
    obtain ⟨pm, pr⟩ := period_plain rep (c := .request b) trivial
    rw [pm, pr]
    have inv : invalidatesB (decode (H.named (.request b))) (Command.request b).issuer
        (Command.request b).tag (Command.request b).pos = false := rfl
    rw [inv, recw]
    exact ⟨rep.mode, by simp [Command.event, Book.step]⟩
  | condition x => exact plain trivial (by simp [Command.event]) rfl
  | scan => exact plain trivial (by simp [Command.event]) rfl
  | move b f => exact target rfl trivial (by simp [Command.event])
  | note b n => exact target rfl trivial (by simp [Command.event])
  | located b => exact target rfl trivial (by simp [Command.event])
  | responsible b p => exact target rfl trivial (by simp [Command.event])
  | contradiction b => exact target rfl trivial (by simp [Command.event])
  | transfer b p d => exact target rfl trivial (by simp [Command.event])
  | resolved b => exact target rfl trivial (by simp [Command.event])
  | grant b => exact target rfl trivial (by simp [Command.event])
  | release b => exact target rfl trivial (by simp [Command.event])

/-! The host's step represents the checker's step. -/

/-- An empty slot changes only through a command that carries its binding or a reconciliation
that lists it, and the host stores the binding of either. -/
theorem fresh_slot (on : Bool) (c : Command) (v : Visit UInt64)
    (ne : ({} : Slot).step on v c.event ≠ {}) : ∃ b ∈ c.newKeys, b.visit = v := by
  cases c with
  | service t => cases t <;> exact absurd rfl ne
  | condition x => exact absurd rfl ne
  | scan => exact absurd rfl ne
  | request b => exact absurd rfl ne
  | reconcile m =>
    cases hc : (m.map Binding.visit).contains v
    · simp only [Command.event, Slot.step, hc] at ne
      exact absurd rfl ne
    · obtain ⟨b, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      exact ⟨b, mem, eq⟩
  | move b f =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | note b n =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | located b =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | responsible b p =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | contradiction b =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | transfer b p d =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | resolved b =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | grant b =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne
  | release b =>
    by_cases e : b.visit = v
    · exact ⟨b, by simp [Command.newKeys, Command.target?], e⟩
    · simp [Command.event, Slot.step, e] at ne

theorem slots_apply {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : Command)
    (b : Binding) : (H.apply c).slots b = if c.Touches b then
      encode (stepB (run h).on b.issuer (decode (H.slots b)) c.tag c.pos (c.x b))
      else H.slots b := by
  have on : (H.mode == 2) = (run h).on := by rw [rep.mode, on_word]; rfl
  simp only [Host.apply]
  split
  · rw [on, slot_reply 0 b.issuer (rep.valid b) c b]
  · rfl

theorem Host.Represents.step {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (c : Command) : (H.apply c).Represents (h ++ [c.event]) := by
  obtain ⟨pm, pr⟩ := period_spec rep c
  refine ⟨fun b => ?_, fun b => ?_, by rw [run_concat]; exact pm,
    by rw [run_concat]; exact pr, fun v ne => ?_⟩
  · rw [slots_apply rep]
    split
    · exact valid_encode _
    · exact rep.valid b
  · rw [slots_apply rep, run_concat, step_slots, ← rep.slots b, step_command]
    split
    · rw [decode_encode]
    · rfl
  · rw [run_concat, step_slots] at ne
    by_cases old : (run h).slots v = {}
    · rw [old] at ne
      obtain ⟨b, mem, eq⟩ := fresh_slot (run h).on c v ne
      exact ⟨b, mem_keys_fresh mem, eq⟩
    · obtain ⟨b, mem, eq⟩ := rep.covered v old
      exact ⟨b, List.mem_append_left _ mem, eq⟩

/-- The host after a command list from the empty host. -/
def Host.run (cmds : List Command) : Host := cmds.foldl Host.apply Host.empty

theorem Host.run_concat (cmds : List Command) (c : Command) :
    Host.run (cmds ++ [c]) = (Host.run cmds).apply c := by
  simp [Host.run, List.foldl_append]

/-- The host's words after every command list represent the checker's run of its events. -/
theorem represents_run (cmds : List Command) :
    (Host.run cmds).Represents (cmds.map Command.event) := by
  induction cmds using Issued.concat_induction with
  | nil => exact represents_empty
  | concat cmds c ih =>
    rw [Host.run_concat, List.map_append, List.map_singleton]
    exact ih.step c

/-! The reply to a proposed grant. -/

theorem here_runway (k r : Binding) :
    (k.airport == r.airport && k.strip == r.strip) = decide (k.visit.runway = r.visit.runway) := by
  show _ = decide (runwayOf k.airport k.strip = runwayOf r.airport r.strip)
  rw [Bool.eq_iff_iff]
  simp [runwayOf_inj]

theorem survey_step (id : UInt64) (a o g : Bool) {w : SlotWords} (ok : slotValid w = true)
    (k r : Binding) :
    survey id (bit a) (bit o) (bit g) w k.airport k.strip r.airport r.strip =
      ⟨id, 0, bit (a || (conflictedB (decode w) || (decode w).uncertain)),
        bit (o || (decide (k.visit.runway = r.visit.runway) && (decode w).duty.unresolved)),
        bit (g || (decide (k.visit.runway = r.visit.runway) && (decode w).granted))⟩ := by
  simp only [survey, ok, isFlag_bit, flag_bit, Bool.and_self, ↓reduceIte, here_runway,
    Bool.or_assoc]

theorem survey_fold (slots : Binding → SlotWords) (valid : ∀ b, slotValid (slots b) = true)
    (r : Binding) (l : List Binding) (a o g : Bool) :
    l.foldl (fun acc k =>
      let x := survey 0 acc.1 acc.2.1 acc.2.2 (slots k) k.airport k.strip r.airport r.strip
      (x.disputed, x.occupied, x.held)) (bit a, bit o, bit g) =
      (bit (a || l.any fun k =>
          conflictedB (decode (slots k)) || (decode (slots k)).uncertain),
        bit (o || l.any fun k =>
          decide (k.visit.runway = r.visit.runway) && (decode (slots k)).duty.unresolved),
        bit (g || l.any fun k =>
          decide (k.visit.runway = r.visit.runway) && (decode (slots k)).granted)) := by
  induction l generalizing a o g with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldl_cons, survey_step 0 a o g (valid k), ih, List.any_cons, Bool.or_assoc]

/-- A test over the stored bindings agrees with the same test over the movements that the
checker has seen, when the test holds only of seen movements whose slots are not empty. -/
theorem keys_any {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (q : Visit UInt64 → Bool) (seen : ∀ v, q v = true → v ∈ (run h).seen)
    (full : ∀ v, q v = true → (run h).slots v ≠ {}) :
    H.keys.any (fun k => q k.visit) = (run h).seen.any q := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨k, -, t⟩
    exact ⟨k.visit, seen _ t, t⟩
  · rintro ⟨v, -, t⟩
    obtain ⟨k, mem, rfl⟩ := rep.covered v (full v t)
    exact ⟨k, mem, t⟩

theorem reply_words (id : UInt64) (m : Mode) (rc d o g : Bool) :
    reply id (modeWord m) (bit rc) (bit d) (bit o) (bit g) =
      let st : Status := match m with
        | .closed => .closed
        | .lost => .lost
        | .on => if rc then .recovered else if d then .unknown else .pending
      ⟨id, 0, st.code, bit !o, bit !g, bit (st == .recovered && !o && !g)⟩ := by
  cases m <;> cases rc <;> cases d <;> cases o <;> cases g <;> rfl

/-- The reply words to a proposed grant for a binding are the checker's reply. -/
theorem answer_spec {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (r : Binding) :
    H.answer r = ⟨0, 0, (run h).authority.code, bit ((run h).free r.visit.runway),
      bit ((run h).unheld r.visit.runway), bit ((run h).grant r.visit)⟩ := by
  have book := run_represents h
  have slotEq : ∀ b, ofB (decode (H.slots b)) = (run h).slots b.visit := rep.slots
  have relSeen : ∀ v, ((run h).slots v).relevant = true → v ∈ (run h).seen :=
    fun v r => seen_of_relevant book ((relevant_iff book v).mp r)
  have disputed := keys_any rep
    (fun v => ((run h).slots v).conflicted || ((run h).slots v).uncertain)
    (fun v t => by
      rcases Bool.or_eq_true _ _ ▸ t with c | u
      · exact seen_of_names book (conflicted_named ((book.slots v).conflicted.mp c))
      · exact seen_of_names book (uncertain_named ((book.slots v).uncertain.mp u)))
    (fun v t eq => by rw [eq] at t; cases t)
  have occupied := keys_any rep
    (fun v => decide (v.runway = r.visit.runway) && ((run h).slots v).duty.unresolved)
    (fun v t => relSeen v (by
      simp only [Bool.and_eq_true] at t
      simp [Slot.relevant, t.2]))
    (fun v t eq => by rw [eq] at t; simp [Issued.Flags.unresolved] at t)
  have held := keys_any rep
    (fun v => decide (v.runway = r.visit.runway) && ((run h).slots v).granted)
    (fun v t => relSeen v (by
      simp only [Bool.and_eq_true] at t
      simp [Slot.relevant, t.2]))
    (fun v t eq => by rw [eq] at t; simp at t)
  unfold Host.answer Host.surveyFold
  rw [show ((0 : UInt64), (0 : UInt64), (0 : UInt64)) = (bit false, bit false, bit false) from rfl,
    survey_fold H.slots rep.valid r H.keys false false false]
  simp only [Bool.false_or]
  have dec : ∀ k : Binding, (conflictedB (decode (H.slots k)) || (decode (H.slots k)).uncertain) =
      (((run h).slots k.visit).conflicted || ((run h).slots k.visit).uncertain) := by
    intro k
    rw [← slotEq]
    rfl
  have unres : ∀ k : Binding, (decode (H.slots k)).duty.unresolved =
      ((run h).slots k.visit).duty.unresolved := by
    intro k
    rw [← slotEq]
    rfl
  have gr : ∀ k : Binding, (decode (H.slots k)).granted = ((run h).slots k.visit).granted := by
    intro k
    rw [← slotEq]
    rfl
  simp only [dec, unres, gr, disputed, occupied, held]
  rw [rep.mode, rep.recovered, reply_words 0]
  have free : (run h).free r.visit.runway = !(run h).seen.any
      (fun v => decide (v.runway = r.visit.runway) && ((run h).slots v).duty.unresolved) := by
    simp [Book.free, List.all_eq_not_any_not]
  have unheld : (run h).unheld r.visit.runway = !(run h).seen.any
      (fun v => decide (v.runway = r.visit.runway) && ((run h).slots v).granted) := by
    simp [Book.unheld, List.all_eq_not_any_not]
  have disp : (run h).disputed = (run h).seen.any
      (fun v => ((run h).slots v).conflicted || ((run h).slots v).uncertain) := rfl
  rw [← free, ← unheld, ← disp]
  unfold Book.grant Book.reply Reply.granted Book.authority
  cases (run h).mode <;> rfl

/-! Words that the host has not stored, and identity words. -/

theorem ofB_inj {s t : SlotB} (e : ofB s = ofB t) : s = t := by
  obtain ⟨d, a1, a2, a3, a4, a5, c, a6, a7, a8, a9, a10, a11, a12⟩ := s
  obtain ⟨d', b1, b2, b3, b4, b5, c', b6, b7, b8, b9, b10, b11, b12⟩ := t
  simp only [ofB, Slot.mk.injEq, Id.mk.injEq, UInt64.toNat_inj] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- A binding that the host has not stored has zero words. -/
theorem unstored_zero {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) {b : Binding}
    (k : b ∉ H.keys) : H.slots b = zeroSlot := by
  have empty : (run h).slots b.visit = {} := by
    by_cases ne : (run h).slots b.visit = {}
    · exact ne
    · obtain ⟨k', mem, eq⟩ := rep.covered _ ne
      rw [Binding.visit_inj.mp eq] at mem
      exact absurd mem k
  have e : ofB (decode (H.slots b)) = ofB (decode zeroSlot) := by rw [rep.slots, empty]; rfl
  rw [← encode_decode (rep.valid b), ofB_inj e]
  rfl

theorem period_id (id mode recovered tag : UInt64) (w : SlotWords) (iss p x ok : UInt64) :
    period id mode recovered tag w iss p x ok =
      { period 0 mode recovered tag w iss p x ok with id := id } := by
  unfold period
  repeat' split
  all_goals rfl

theorem account_id (id acc : UInt64) (w : SlotWords) (listed : UInt64) :
    account id acc w listed = (id, (account 0 acc w listed).2) := by
  unfold account
  split <;> rfl

theorem reply_id (id mode recovered d o g : UInt64) :
    reply id mode recovered d o g = { reply 0 mode recovered d o g with id := id } := by
  unfold reply
  split <;> rfl

theorem period_code {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : Command) :
    (period 0 H.mode H.recovered c.tag (H.named c) c.issuer c.pos c.xPeriod (c.okOf H)).code =
      0 := by
  have okm : H.mode ≤ 2 := by rw [rep.mode]; exact modeWord_le _
  have okr : isFlag H.recovered = true := by rw [rep.recovered]; exact isFlag_bit _
  rw [period_reply okm okr (named_valid rep c) c c.issuer (okOf_flag rep c)]
  repeat' split
  all_goals rfl

/-! The words as the host lists them. -/

def SlotWords.list (w : SlotWords) : List UInt64 :=
  [w.opened, w.entered, w.clear, w.completed, w.cancelled, w.acknowledged, w.stopped, w.reported,
    w.occupying, w.seen, w.located, w.responsible, w.transferred, w.controller, w.uncertain,
    w.contested, w.judged, w.freshLocated, w.freshResponsible, w.known, w.granted]

def SlotReply.list (r : SlotReply) : List UInt64 := [r.id, r.code] ++ r.words.list

def PeriodReply.list (r : PeriodReply) : List UInt64 := [r.id, r.code, r.mode, r.recovered]

def SurveyReply.list (r : SurveyReply) : List UInt64 :=
  [r.id, r.code, r.disputed, r.occupied, r.held]

def ReplyWords.list (r : ReplyWords) : List UInt64 :=
  [r.id, r.code, r.status, r.free, r.unheld, r.granted]

/-! Ranges of words. -/

theorem isFlag_iff (w : UInt64) : isFlag w = true ↔ w ≤ 1 := by simp [isFlag]

/-- A slot is valid when every word but the controller, the fourteenth, is at most 1. -/
theorem slotValid_iff (w : SlotWords) :
    slotValid w = true ↔ ∀ y ∈ w.list.eraseIdx 13, y ≤ 1 := by
  simp [slotValid, isFlag, SlotWords.list, and_assoc]

theorem paramsValid_iff (tag x : UInt64) : paramsValid tag x = true ↔ (tag = 20 → x ≤ 2) := by
  by_cases t : tag = 20 <;> simp [paramsValid, t]

theorem flagParamValid_iff (tag x : UInt64) :
    flagParamValid tag x = true ↔ (tag = 22 → x ≤ 1) := by
  by_cases t : tag = 22 <;> simp [flagParamValid, isFlag, t]

end Demos.ATC.Tower
