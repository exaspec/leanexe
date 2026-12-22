module

public import Demos.ATC.TowerVerified
public import Demos.ATC.TowerHost
public import Verified.Call

@[expose] public section

/-! The exports of `atcTower.wasm`.  Every export takes an identity word first and returns it
first, so that the host can match each reply to its call, and every export but `account`
returns a code word next.  Words are listed in host order, and a slot's words follow the fields
of `Demos.ATC.Tower.SlotWords`.

| Export | Index | Arguments | Results |
|---|---|---|---|
| `slot` | 21 | id, on, issuer, slot (21), tag, p, x | id, code, slot (21) |
| `period` | 23 | id, mode, recovered, tag, slot (21), issuer, p, x, ok | id, code, mode, recovered |
| `account` | 24 | id, accumulator, slot (21), listed | id, accumulator |
| `survey` | 25 | id, d, o, g, slot (21), airport, strip, airport', strip' | id, code, d, o, g |
| `reply` | 26 | id, mode, recovered, d, o, g | id, code, status, free, unheld, granted |

The words `d`, `o`, and `g` are the flags of a dispute, an occupied runway, and a held runway
that `survey` accumulates over the stored slots.

The module keeps no state between calls: every call keeps the store, and the host keeps the
mode word, the recovered word, and one slot for each binding that it has stored.
`Demos.ATC.Tower.Behavior` states each export on arbitrary words, and `Demos.ATC.Tower.Series`
states the calls of a host that follows the rules of `Demos.ATC.Tower.Host.apply` over any
finite list of commands, with the specification's answers.

## Host assumptions

`Demos.ATC.Tower.Series` holds for the host of `Demos.ATC.Tower.Host.apply`, whose calls the
rules below describe, on every finite command list.  Its answers are the specification's
answers about the history of the commands' events, so they describe the airport under these
conditions, which the module cannot check.

* The host passes the events of the record once each, in record order, as commands, and the
  history of the specification is the list of their events.  The input conditions
  `Demos.ATC.Tower.GrantsFollow`, `Demos.ATC.Tower.GrantsRecorded`, and
  `Demos.ATC.Tower.RecordComplete`, and the conditions on sources in the source module's
  documentation, are further conditions on that record, which `Series` does not use.
  `Demos.ATC.Tower.ledger_words` and `Demos.ATC.Tower.traffic_words` state what the first and
  the third give for the host's words.
* The host binds each movement to one `Demos.ATC.Issued.Binding`, whose words give the key,
  the airport, the runway strip, the point, the aircraft, and the issuing position.  Two
  bindings name the same movement only if they are equal, so a host that gave one movement two
  bindings would keep two slots for it.  Position words name positions by equality.

The rules of `Demos.ATC.Tower.Host.apply` are these.

* The host starts with the mode word 0, the recovered word 0, and no stored slot.  A slot that it
  has not stored has zero words.  A command carries a binding when it is a movement fact, a
  report, a position determination, a responsibility, a contradiction, a transfer, a resolution,
  a proposed grant, a recorded grant, or a release.  The host stores the binding of every such
  command but a proposed grant, and every binding on a reconciliation's list, after the stored
  ones, each once and in the order of first appearance, and it never removes one.  It stores
  the words that `slot` and `period` return and passes stored words back unchanged.  Under
  these rules every reply has code 0 (`Demos.ATC.Tower.period_code` and
  `Demos.ATC.Tower.slot_reply`), so a nonzero code means that the host broke a rule.
* A proposed grant for a binding folds `survey` from the words 0, 0, 0 over the stored bindings
  in storage order, with each stored binding's airport and strip words and the proposed
  binding's, and then calls `reply` with the mode word, the recovered word, and the folded
  words.
* A reconciliation folds `account` from 1 over the stored bindings and then over the listed
  bindings that it has not stored, each once, with the listed word 1 for a binding on its list
  and 0 otherwise.
* Every command then calls `period` with the mode word, the recovered word, the command's tag,
  the words of the slot of the binding that it carries (zero words for a transition, a condition
  change, a scan, and a reconciliation), the issuing position word of that binding (0 when it
  carries none), the position word of a responsibility or a transfer (0 otherwise), the outcome
  word of a transfer (0 otherwise), and the result of the fold for a reconciliation (0
  otherwise).
* A command that carries a binding, other than a proposed grant, then calls `slot` on that
  binding's slot.  A transition, a condition change, or a reconciliation calls `slot` on every
  stored slot, the newly listed ones included.  Each call passes 1 as `on` when the mode word
  before the command is 2 and 0 otherwise, the binding's issuing position word, the tag, the
  position word as for `period`, and as `x` the outcome word of a transfer, 1 for a binding on
  the reconciliation's list, and 0 otherwise.  A scan calls only `period`.

Identity words are arbitrary: every statement quantifies each call's identity word.  The
module's `release` export, function 1, belongs to its allocator and is unrelated to the event
tag 25. -/

namespace Demos.ATC.Tower

open Wasm LeanExe.Pipeline
open Issued (Binding Visit)

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

/-- Every run of function `k` returns words that meet `P` and keeps the store. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args : List UInt64) (P : List UInt64 → Prop) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ res, vs = (res.map Value.i64).reverse ∧ P res

theorem answers_of {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit} {k : Nat}
    {args res : List UInt64} {P : List UInt64 → Prop} (ran : Returned mod env store k args res)
    (hp : P res) : Answers mod env store k args P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, res, hv, hp⟩

/-! Calls. -/

theorem call_slot (env : HostEnv Unit) (store : Store Unit) (id on issuer : UInt64)
    (w : SlotWords) (tag p x : UInt64) :
    Returned compiled.module env store 21 ([id, on, issuer] ++ w.list ++ [tag, p, x])
      (slot id on issuer w tag p x).list := by
  have h := compiled.slot.pure env store (id, on, issuer, w, tag, p, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_period (env : HostEnv Unit) (store : Store Unit) (id mode recovered tag : UInt64)
    (w : SlotWords) (issuer p x ok : UInt64) :
    Returned compiled.module env store 23
      ([id, mode, recovered, tag] ++ w.list ++ [issuer, p, x, ok])
      (period id mode recovered tag w issuer p x ok).list := by
  have h := compiled.period.pure env store (id, mode, recovered, tag, w, issuer, p, x, ok)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_account (env : HostEnv Unit) (store : Store Unit) (id acc : UInt64) (w : SlotWords)
    (listed : UInt64) :
    Returned compiled.module env store 24 ([id, acc] ++ w.list ++ [listed])
      [(account id acc w listed).1, (account id acc w listed).2] := by
  have h := compiled.account.pure env store (id, acc, w, listed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_survey (env : HostEnv Unit) (store : Store Unit) (id d o g : UInt64)
    (w : SlotWords) (airport strip airport' strip' : UInt64) :
    Returned compiled.module env store 25
      ([id, d, o, g] ++ w.list ++ [airport, strip, airport', strip'])
      (survey id d o g w airport strip airport' strip').list := by
  have h := compiled.survey.pure env store (id, d, o, g, w, airport, strip, airport', strip')
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_reply (env : HostEnv Unit) (store : Store Unit) (id mode recovered d o g : UInt64) :
    Returned compiled.module env store 26 [id, mode, recovered, d, o, g]
      (reply id mode recovered d o g).list := by
  have h := compiled.reply.pure env store (id, mode, recovered, d, o, g)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! Raw words. -/

/-- The flag words of a slot are at most 1: every word but the controller, the fourteenth. -/
def Flags (w : SlotWords) : Prop := ∀ y ∈ w.list.eraseIdx 13, y ≤ 1

instance (w : SlotWords) : Decidable (Flags w) := by unfold Flags; infer_instance

/-- The code of `slot` on arbitrary words. -/
def slotCode (w : SlotWords) (on tag x : UInt64) : UInt64 :=
  if Flags w ∧ on ≤ 1 ∧ (tag = 20 → x ≤ 2) ∧ (tag = 22 → x ≤ 1) then
    (if tag ≤ 25 then 0 else 1) else 2

/-- The code of `period` on arbitrary words. -/
def periodCode (mode recovered tag : UInt64) (w : SlotWords) (x ok : UInt64) : UInt64 :=
  if mode ≤ 2 ∧ recovered ≤ 1 ∧ Flags w ∧ (tag = 20 → x ≤ 2) ∧ ok ≤ 1 then
    (if tag ≤ 25 then 0 else 1) else 2

/-- The status word of `reply` on valid words. -/
def statusWord (mode recovered d : UInt64) : UInt64 :=
  if mode = 0 then 4 else if mode = 1 then 5 else if recovered = 1 then 1 else if d = 1 then 3
  else 2

/-- Each export on arbitrary words.  The id word returns first.  A code of 2 marks an invalid
word: a flag word above 1, a slot word above 1 other than the controller, a mode word above 2,
an accumulator above 1, a transfer outcome above 2, or a reconciliation's listed word above 1.
A code of 1 marks a tag above 25.  A nonzero code returns the stored words as received.  For
code 0, `slot` returns valid words, unchanged for a scan and a proposed grant, and otherwise the
checker's step of the movement's slot for every command that touches it with the same tag and
issuing position, with the same position word for a responsibility and a transfer and the same
word `x` for a transfer and a reconciliation.  `period` sets the mode of a transition and clears
the recovered word on a transition and a condition change, sets it on a reconciliation from the
operating mode and the word `ok`, keeps it on a scan, and otherwise clears it when the checker's
`Demos.ATC.Tower.Book.invalidates` holds of the event on every book whose slot for the named
movement is the decoded words.  `account` returns 2 for invalid words and otherwise the
accumulator's step by the decoded slot's readiness or irrelevance; `survey` and `reply` return
the words stated, and `reply` returns zeros for invalid words. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ id on issuer (w : SlotWords) tag p x,
      Answers mod env store 21 ([id, on, issuer] ++ w.list ++ [tag, p, x]) fun res =>
        ∃ r : SlotReply, res = r.list ∧ r.id = id ∧ r.code = slotCode w on tag x ∧
          (r.code ≠ 0 → r.words = w) ∧
          (r.code = 0 → Flags r.words ∧ (tag = 16 ∨ tag = 23 → r.words = w) ∧
            ∀ (c : Command) (b : Binding), c.Touches b → c.tag = tag → b.issuer = issuer →
              (tag = 18 ∨ tag = 20 → c.pos = p) → (tag = 20 ∨ tag = 22 → c.x b = x) →
              ofB (decode r.words) = (ofB (decode w)).step (on == 1) b.visit c.event)) ∧
    (∀ id mode recovered tag (w : SlotWords) issuer p x ok,
      Answers mod env store 23 ([id, mode, recovered, tag] ++ w.list ++ [issuer, p, x, ok])
        fun res => ∃ r : PeriodReply, res = r.list ∧ r.id = id ∧
          r.code = periodCode mode recovered tag w x ok ∧
          (r.code ≠ 0 → r.mode = mode ∧ r.recovered = recovered) ∧
          (r.code = 0 →
            (tag = 11 → r.mode = 0 ∧ r.recovered = 0) ∧
            (tag = 12 → r.mode = 1 ∧ r.recovered = 0) ∧
            (tag = 13 → r.mode = 2 ∧ r.recovered = 0) ∧
            (tag = 14 → r.mode = mode ∧ r.recovered = 0) ∧
            (tag = 16 → r.mode = mode ∧ r.recovered = recovered) ∧
            (tag = 22 → r.mode = mode ∧ r.recovered = bit (mode == 2 && ok == 1)) ∧
            ∀ (bk : Book UInt64) (c : Command) (b : Binding), c.target? = some b →
              c.tag = tag → b.issuer = issuer → (tag = 18 → c.pos = p) →
              bk.slots b.visit = ofB (decode w) →
              r.mode = mode ∧ r.recovered = bit (recovered == 1 && !bk.invalidates c.event))) ∧
    (∀ id acc (w : SlotWords) listed,
      Returned mod env store 24 ([id, acc] ++ w.list ++ [listed])
        [id, if acc ≤ 1 ∧ Flags w ∧ listed ≤ 1 then
          bit (acc == 1 && if listed == 1 then
            (ofB (decode w)).located && (ofB (decode w)).responsible &&
              !(ofB (decode w)).conflicted
            else !(ofB (decode w)).relevant)
          else 2]) ∧
    (∀ id d o g (w : SlotWords) airport strip airport' strip',
      Returned mod env store 25 ([id, d, o, g] ++ w.list ++ [airport, strip, airport', strip'])
        (if d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 ∧ Flags w then
          [id, 0, bit (d == 1 || (ofB (decode w)).conflicted || (ofB (decode w)).uncertain),
            bit (o == 1 || (airport == airport' && strip == strip' &&
              (ofB (decode w)).duty.unresolved)),
            bit (g == 1 || (airport == airport' && strip == strip' && (ofB (decode w)).granted))]
        else [id, 2, d, o, g])) ∧
    (∀ id mode recovered d o g,
      Returned mod env store 26 [id, mode, recovered, d, o, g]
        (if mode ≤ 2 ∧ recovered ≤ 1 ∧ d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 then
          [id, 0, statusWord mode recovered d, bit (o == 0), bit (g == 0),
            bit (statusWord mode recovered d == 1 && o == 0 && g == 0)]
        else [id, 2, 0, 0, 0, 0]))

theorem flags_iff (w : SlotWords) : slotValid w = true ↔ Flags w := slotValid_iff w

theorem slot_cond (w : SlotWords) (on tag x : UInt64) :
    (slotValid w && isFlag on && paramsValid tag x && flagParamValid tag x) = true ↔
      Flags w ∧ on ≤ 1 ∧ (tag = 20 → x ≤ 2) ∧ (tag = 22 → x ≤ 1) := by
  simp only [Bool.and_eq_true, flags_iff, isFlag_iff, paramsValid_iff, flagParamValid_iff,
    and_assoc]

theorem slot_raw (id on issuer : UInt64) (w : SlotWords) (tag p x : UInt64) :
    ∃ r : SlotReply, (slot id on issuer w tag p x).list = r.list ∧ r.id = id ∧
      r.code = slotCode w on tag x ∧ (r.code ≠ 0 → r.words = w) ∧
      (r.code = 0 → Flags r.words ∧ (tag = 16 ∨ tag = 23 → r.words = w) ∧
        ∀ (c : Command) (b : Binding), c.Touches b → c.tag = tag → b.issuer = issuer →
          (tag = 18 ∨ tag = 20 → c.pos = p) → (tag = 20 ∨ tag = 22 → c.x b = x) →
          ofB (decode r.words) = (ofB (decode w)).step (on == 1) b.visit c.event) := by
  by_cases ok : Flags w ∧ on ≤ 1 ∧ (tag = 20 → x ≤ 2) ∧ (tag = 22 → x ≤ 1)
  · have cond := (slot_cond w on tag x).mpr ok
    have valid : slotValid w = true := (flags_iff w).mpr ok.1
    by_cases le : tag ≤ 25
    · have e : slot id on issuer w tag p x =
          ⟨id, 0, encode (stepB (flag on) issuer (decode w) tag p x)⟩ := by
        unfold slot
        rw [ite_eq_left cond, ite_eq_left le]
      have code : slotCode w on tag x = 0 := by
        unfold slotCode
        rw [ite_eq_left ok, ite_eq_left le]
      refine ⟨_, by rw [e], rfl, code.symm, fun n => absurd rfl n,
        fun _ => ⟨(flags_iff _).mp (valid_encode _), fun t => ?_, ?_⟩⟩
      · show encode (stepB (flag on) issuer (decode w) tag p x) = w
        rcases t with rfl | rfl
        · rw [stepB_16, encode_decode valid]
        · rw [stepB_23, encode_decode valid]
      · intro c b t tg is hp hx
        subst tg is
        show ofB (decode (encode (stepB (flag on) b.issuer (decode w) c.tag p x))) = _
        rw [decode_encode, stepB_params (flag on) b.issuer (decode w) c b hp hx, step_command,
          ite_eq_left t]
        rfl
    · have e : slot id on issuer w tag p x = ⟨id, 1, w⟩ := by
        unfold slot
        rw [ite_eq_left cond, ite_eq_right le]
      have code : slotCode w on tag x = 1 := by
        unfold slotCode
        rw [ite_eq_left ok, ite_eq_right le]
      exact ⟨_, by rw [e], rfl, code.symm, fun _ => rfl,
        fun n => absurd n (by decide : (1 : UInt64) ≠ 0)⟩
  · have nb : ¬ (slotValid w && isFlag on && paramsValid tag x && flagParamValid tag x) = true :=
      fun c => ok ((slot_cond w on tag x).mp c)
    have e : slot id on issuer w tag p x = ⟨id, 2, w⟩ := by
      unfold slot
      rw [ite_eq_right nb]
    have code : slotCode w on tag x = 2 := by
      unfold slotCode
      rw [ite_eq_right ok]
    exact ⟨_, by rw [e], rfl, code.symm, fun _ => rfl,
      fun n => absurd n (by decide : (2 : UInt64) ≠ 0)⟩

/-- A command that carries a binding is neither a transition, a condition change, a scan, nor a
reconciliation. -/
theorem Command.target_tag {c : Command} {b : Binding} (t : c.target? = some b) :
    c.tag ≠ 11 ∧ c.tag ≠ 12 ∧ c.tag ≠ 13 ∧ c.tag ≠ 14 ∧ c.tag ≠ 16 ∧ c.tag ≠ 22 := by
  cases c with
  | move b' f =>
    have n := UInt64.le_iff_toNat_le.mp (tagOf_le' f)
    simp only [UInt64.reduceToNat] at n
    simp only [Command.tag]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;>
      (have := congrArg UInt64.toNat e; simp only [UInt64.reduceToNat] at this; omega)
  | service _ => simp [Command.target?] at t
  | condition _ => simp [Command.target?] at t
  | scan => simp [Command.target?] at t
  | reconcile _ => simp [Command.target?] at t
  | _ => simp only [Command.tag]; decide

theorem period_cond (mode recovered tag : UInt64) (w : SlotWords) (x ok : UInt64) :
    (decide (mode ≤ 2) && isFlag recovered && slotValid w && paramsValid tag x && isFlag ok) =
        true ↔
      mode ≤ 2 ∧ recovered ≤ 1 ∧ Flags w ∧ (tag = 20 → x ≤ 2) ∧ ok ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, flags_iff, isFlag_iff, paramsValid_iff,
    and_assoc]

theorem period_raw (id mode recovered tag : UInt64) (w : SlotWords) (issuer p x ok : UInt64) :
    ∃ r : PeriodReply, (period id mode recovered tag w issuer p x ok).list = r.list ∧
      r.id = id ∧ r.code = periodCode mode recovered tag w x ok ∧
      (r.code ≠ 0 → r.mode = mode ∧ r.recovered = recovered) ∧
      (r.code = 0 →
        (tag = 11 → r.mode = 0 ∧ r.recovered = 0) ∧
        (tag = 12 → r.mode = 1 ∧ r.recovered = 0) ∧
        (tag = 13 → r.mode = 2 ∧ r.recovered = 0) ∧
        (tag = 14 → r.mode = mode ∧ r.recovered = 0) ∧
        (tag = 16 → r.mode = mode ∧ r.recovered = recovered) ∧
        (tag = 22 → r.mode = mode ∧ r.recovered = bit (mode == 2 && ok == 1)) ∧
        ∀ (bk : Book UInt64) (c : Command) (b : Binding), c.target? = some b →
          c.tag = tag → b.issuer = issuer → (tag = 18 → c.pos = p) →
          bk.slots b.visit = ofB (decode w) →
          r.mode = mode ∧ r.recovered = bit (recovered == 1 && !bk.invalidates c.event)) := by
  by_cases okw : mode ≤ 2 ∧ recovered ≤ 1 ∧ Flags w ∧ (tag = 20 → x ≤ 2) ∧ ok ≤ 1
  · have cond := (period_cond mode recovered tag w x ok).mpr okw
    by_cases le : tag ≤ 25
    · have code : periodCode mode recovered tag w x ok = 0 := by
        unfold periodCode
        rw [ite_eq_left okw, ite_eq_left le]
      have e : period id mode recovered tag w issuer p x ok =
          if tag = 11 then ⟨id, 0, 0, 0⟩
          else if tag = 12 then ⟨id, 0, 1, 0⟩
          else if tag = 13 then ⟨id, 0, 2, 0⟩
          else if tag = 22 then ⟨id, 0, mode, bit (mode == 2 && flag ok)⟩
          else ⟨id, 0, mode, bit (flag recovered && !invalidatesB (decode w) issuer tag p)⟩ := by
        unfold period
        rw [ite_eq_left cond, ite_eq_left le]
      refine ⟨_, by rw [e], ?_, ?_, fun n => ?_, fun _ => ⟨fun t => ?_, fun t => ?_,
        fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩⟩
      · repeat' split
        all_goals rfl
      · rw [code]
        repeat' split
        all_goals rfl
      · exfalso
        apply n
        repeat' split
        all_goals rfl
      · subst t
        exact ⟨rfl, rfl⟩
      · subst t
        exact ⟨rfl, rfl⟩
      · subst t
        exact ⟨rfl, rfl⟩
      · subst t
        refine ⟨rfl, ?_⟩
        simp [invalidatesB, bit]
      · subst t
        refine ⟨rfl, ?_⟩
        simp only [show ((16 : UInt64) = 11) = False by decide,
          show ((16 : UInt64) = 12) = False by decide, show ((16 : UInt64) = 13) = False by decide,
          show ((16 : UInt64) = 22) = False by decide, ↓reduceIte]
        simp only [invalidatesB, show ((16 : UInt64) ≤ 10) = False by decide,
          show ((16 : UInt64) = 17 ∨ (16 : UInt64) = 21) = False by decide,
          show ((16 : UInt64) = 18) = False by decide, true_or, ↓reduceIte, Bool.not_false,
          Bool.and_true]
        exact bit_flag ((isFlag_iff _).mpr okw.2.1)
      · subst t
        exact ⟨rfl, rfl⟩
      · intro bk c b t tg is hp slot
        obtain ⟨n11, n12, n13, -, -, n22⟩ := Command.target_tag t
        rw [tg] at n11 n12 n13 n22
        simp only [n11, n12, n13, n22, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        rw [invalidatesB_book bk (decode w) c b t slot, tg, is]
        by_cases t18 : tag = 18
        · rw [hp t18]
          rfl
        · rw [invalidatesB_pos (decode w) issuer c.pos p t18]
          rfl
    · have code : periodCode mode recovered tag w x ok = 1 := by
        unfold periodCode
        rw [ite_eq_left okw, ite_eq_right le]
      have e : period id mode recovered tag w issuer p x ok = ⟨id, 1, mode, recovered⟩ := by
        unfold period
        rw [ite_eq_left cond, ite_eq_right le]
      exact ⟨_, by rw [e], rfl, code.symm, fun _ => ⟨rfl, rfl⟩,
        fun n => absurd n (by decide : (1 : UInt64) ≠ 0)⟩
  · have nb : ¬ (decide (mode ≤ 2) && isFlag recovered && slotValid w && paramsValid tag x &&
        isFlag ok) = true := fun c => okw ((period_cond mode recovered tag w x ok).mp c)
    have code : periodCode mode recovered tag w x ok = 2 := by
      unfold periodCode
      rw [ite_eq_right okw]
    have e : period id mode recovered tag w issuer p x ok = ⟨id, 2, mode, recovered⟩ := by
      unfold period
      rw [ite_eq_right nb]
    exact ⟨_, by rw [e], rfl, code.symm, fun _ => ⟨rfl, rfl⟩,
      fun n => absurd n (by decide : (2 : UInt64) ≠ 0)⟩

theorem account_eq (id acc : UInt64) (w : SlotWords) (listed : UInt64) :
    account id acc w listed = (id, if acc ≤ 1 ∧ Flags w ∧ listed ≤ 1 then
      bit (acc == 1 && if listed == 1 then
        (ofB (decode w)).located && (ofB (decode w)).responsible && !(ofB (decode w)).conflicted
        else !(ofB (decode w)).relevant)
      else 2) := by
  have cond : (decide (acc ≤ 1) && slotValid w && isFlag listed) = true ↔
      acc ≤ 1 ∧ Flags w ∧ listed ≤ 1 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, flags_iff, isFlag_iff, and_assoc]
  unfold account
  by_cases ok : acc ≤ 1 ∧ Flags w ∧ listed ≤ 1
  · rw [ite_eq_left (cond.mpr ok), ite_eq_left ok]
    rfl
  · rw [ite_eq_right (fun c => ok (cond.mp c)), ite_eq_right ok]

theorem survey_eq (id d o g : UInt64) (w : SlotWords) (airport strip airport' strip' : UInt64) :
    (survey id d o g w airport strip airport' strip').list =
      (if d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 ∧ Flags w then
        [id, 0, bit (d == 1 || (ofB (decode w)).conflicted || (ofB (decode w)).uncertain),
          bit (o == 1 || (airport == airport' && strip == strip' &&
            (ofB (decode w)).duty.unresolved)),
          bit (g == 1 || (airport == airport' && strip == strip' && (ofB (decode w)).granted))]
      else [id, 2, d, o, g]) := by
  have cond : (isFlag d && isFlag o && isFlag g && slotValid w) = true ↔
      d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 ∧ Flags w := by
    simp only [Bool.and_eq_true, flags_iff, isFlag_iff, and_assoc]
  unfold survey
  by_cases ok : d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 ∧ Flags w
  · rw [ite_eq_left (cond.mpr ok), ite_eq_left ok]
    simp only [SurveyReply.list, flag, Bool.or_assoc]
    rfl
  · rw [ite_eq_right (fun c => ok (cond.mp c)), ite_eq_right ok]
    rfl

theorem reply_eq (id mode recovered d o g : UInt64) :
    (reply id mode recovered d o g).list =
      (if mode ≤ 2 ∧ recovered ≤ 1 ∧ d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 then
        [id, 0, statusWord mode recovered d, bit (o == 0), bit (g == 0),
          bit (statusWord mode recovered d == 1 && o == 0 && g == 0)]
      else [id, 2, 0, 0, 0, 0]) := by
  have cond : (decide (mode ≤ 2) && isFlag recovered && isFlag d && isFlag o && isFlag g) =
      true ↔ mode ≤ 2 ∧ recovered ≤ 1 ∧ d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, isFlag_iff, and_assoc]
  unfold reply
  by_cases ok : mode ≤ 2 ∧ recovered ≤ 1 ∧ d ≤ 1 ∧ o ≤ 1 ∧ g ≤ 1
  · rw [ite_eq_left (cond.mpr ok), ite_eq_left ok]
    rfl
  · rw [ite_eq_right (fun c => ok (cond.mp c)), ite_eq_right ok]
    rfl

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun id on issuer w tag p x => ?_, fun id mode recovered tag w issuer p x ok => ?_,
    fun id acc w listed => ?_, fun id d o g w a s a' s' => ?_,
    fun id mode recovered d o g => ?_⟩
  · obtain ⟨r, e, rest⟩ := slot_raw id on issuer w tag p x
    exact answers_of (call_slot env store id on issuer w tag p x) ⟨r, e, rest⟩
  · obtain ⟨r, e, rest⟩ := period_raw id mode recovered tag w issuer p x ok
    exact answers_of (call_period env store id mode recovered tag w issuer p x ok) ⟨r, e, rest⟩
  · have call := call_account env store id acc w listed
    rw [account_eq] at call
    exact call
  · have call := call_survey env store id d o g w a s a' s'
    rw [survey_eq] at call
    exact call
  · have call := call_reply env store id mode recovered d o g
    rw [reply_eq] at call
    exact call

/-! The host. -/

/-- The words of a slot after the history `h`, read through the specification: valid flags, and
the open duty, occupancy, sighting, position evidence, responsibility, uncertain control,
conflict, control by each position, relevance, and grant of the binding's movement. -/
def SlotMeans (h : List (Event UInt64)) (b : Binding) (w : SlotWords) : Prop :=
  slotValid w = true ∧
    ((decode w).duty.unresolved = true ↔ Obligated h b.visit) ∧
    (w.occupying = 1 ↔ Occupying h b.visit) ∧ (w.seen = 1 ↔ Seen h b.visit) ∧
    (w.located = 1 ↔ Located h b.visit) ∧ (w.responsible = 1 ↔ Responsible h b.visit) ∧
    (w.uncertain = 1 ↔ Uncertain h b.visit) ∧
    (conflictedB (decode w) = true ↔ Conflicted h b.visit) ∧
    (∀ p, controlsB (decode w) b.issuer p = true ↔ Controls h b.visit (position p)) ∧
    (relevantB (decode w) = true ↔ Relevant h b.visit) ∧
    (w.granted = 1 ↔ ActiveGrant h b.visit)

/-- The mode and recovered words after the history `h`, read through the specification. -/
def PeriodMeans (h : List (Event UInt64)) (mode recovered : UInt64) : Prop :=
  (mode = 2 ↔ ServiceOn h) ∧ (mode = 1 ↔ Lost h) ∧ (recovered = 1 ↔ Recovered h)

/-- The calls of `account` over a list of bindings for the reconciliation's list `m`, each on
the accumulator that the previous call returned. -/
def Accounts (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (H : Host)
    (m : List Binding) : UInt64 → List Binding → UInt64 → Prop
  | acc, [], out => out = acc
  | acc, b :: rest, out =>
    (∀ i, Returned mod env store 24 ([i, acc] ++ (H.slots b).list ++ [bit (m.contains b)])
      [i, (account 0 acc (H.slots b) (bit (m.contains b))).2]) ∧
      Accounts mod env store H m (account 0 acc (H.slots b) (bit (m.contains b))).2 rest out

/-- The calls of `survey` over a list of bindings for a proposed grant to the binding `r`, each
on the words that the previous call returned. -/
def Surveys (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (H : Host)
    (r : Binding) : UInt64 × UInt64 × UInt64 → List Binding → UInt64 × UInt64 × UInt64 → Prop
  | acc, [], out => out = acc
  | acc, k :: rest, out =>
    let x := survey 0 acc.1 acc.2.1 acc.2.2 (H.slots k) k.airport k.strip r.airport r.strip
    (∀ i, Returned mod env store 25
      ([i, acc.1, acc.2.1, acc.2.2] ++ (H.slots k).list ++ [k.airport, k.strip, r.airport,
        r.strip])
      [i, 0, x.disputed, x.occupied, x.held]) ∧
      Surveys mod env store H r (x.disputed, x.occupied, x.held) rest out

/-- The calls that the host makes for one command on the words `H` after the history `h`, for
every identity word `i` that it passes, and the meaning of the words that it then stores.  A
proposed grant folds `survey` over the stored bindings and calls `reply`, whose words are the
specification's status, exclusion test, ledger test, and grant before the request.  A
reconciliation folds `account`, whose result is 1 exactly when the list names every relevant
movement and every listed movement is ready.  Every command calls `period`, whose reply gives
the new mode and recovered words, and `slot` on every stored slot that it touches.  After the
command every slot that the host has not stored has zero words, and every slot's words mean the
specification's predicates on the history with the command's event. -/
def EventCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (H : Host)
    (h : List (Event UInt64)) (c : Command) : Prop :=
  (match c with
    | .request r =>
      ∃ d o g, Surveys mod env store H r (0, 0, 0) H.keys (d, o, g) ∧
        ∃ (st : Status) (free unheld grant : Bool), Holds h st ∧
          (free = true ↔ ¬ Occupied h r.visit.runway) ∧
          (unheld = true ↔ ¬ Held h r.visit.runway) ∧ (grant = true ↔ Grant h r.visit) ∧
          ∀ i, Returned mod env store 26 [i, H.mode, H.recovered, d, o, g]
            [i, 0, st.code, bit free, bit unheld, bit grant]
    | .reconcile m =>
      Accounts mod env store H m 1 (H.keys ++ H.fresh m) (H.ok m) ∧
        (H.ok m = 1 ↔ (∀ v, Relevant h v → v ∈ m.map Binding.visit) ∧
          ∀ b ∈ m, Ready h b.visit)
    | _ => True) ∧
  (∀ i, Returned mod env store 23
    ([i, H.mode, H.recovered, c.tag] ++ (H.named c).list ++ [c.issuer, c.pos, c.xPeriod,
      c.okOf H])
    [i, 0, (H.apply c).mode, (H.apply c).recovered]) ∧
  PeriodMeans (h ++ [c.event]) (H.apply c).mode (H.apply c).recovered ∧
  (∀ b ∈ (H.apply c).keys, c.Touches b → ∀ i, Returned mod env store 21
    ([i, bit (H.mode == 2), b.issuer] ++ (H.slots b).list ++ [c.tag, c.pos, c.x b])
    ([i, 0] ++ ((H.apply c).slots b).list)) ∧
  (∀ b, b ∉ (H.apply c).keys → (H.apply c).slots b = zeroSlot) ∧
  ∀ b, SlotMeans (h ++ [c.event]) b ((H.apply c).slots b)

/-- The calls of a list of commands from the words `H` after the history `h`.  Each command's
calls meet `EventCalls`, and the host then stores `H.apply c`.  At the end the words represent
the checker's run of the history. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    Host → List (Event UInt64) → List Command → Prop
  | H, h, [] => H.Represents h
  | H, h, c :: rest =>
    EventCalls mod env store H h c ∧ Calls mod env store (H.apply c) (h ++ [c.event]) rest

theorem slot_means {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (b : Binding) :
    SlotMeans h b (H.slots b) := by
  have book := run_represents h
  have sr := book.slots b.visit
  rw [← rep.slots b] at sr
  have fl : ∀ x : UInt64, x = 1 ↔ flag x = true := fun x => by simp [flag]
  have rel := relevant_iff book b.visit
  rw [← rep.slots b] at rel
  refine ⟨rep.valid b, unresolved_iff sr.duty, (fl _).trans sr.occupying, (fl _).trans sr.seen,
    (fl _).trans sr.located, (fl _).trans sr.responsible, (fl _).trans sr.uncertain,
    sr.conflicted, fun p => ?_, rel, (fl _).trans sr.granted⟩
  rw [← controlsB_spec]
  exact sr.controls _

theorem period_means {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) :
    PeriodMeans h H.mode H.recovered := by
  have book := run_represents h
  refine ⟨?_, ?_, ?_⟩
  · rw [rep.mode, ← book.on]
    cases (run h).mode <;> decide
  · rw [rep.mode, ← book.lost]
    cases (run h).mode <;> decide
  · rw [rep.recovered, ← book.recovered]
    cases (run h).recovered <;> decide

theorem ok_means {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (m : List Binding) :
    H.ok m = 1 ↔ (∀ v, Relevant h v → v ∈ m.map Binding.visit) ∧ ∀ b ∈ m, Ready h b.visit := by
  have book := run_represents h
  rw [ok_spec rep, ← covers_iff book]
  have rd : (run h).ready (m.map Binding.visit) = true ↔ ∀ b ∈ m, Ready h b.visit := by
    unfold Book.ready Ready
    simp only [List.all_map, List.all_eq_true, Function.comp_def, Bool.and_eq_true,
      Bool.not_eq_true']
    refine forall₂_congr fun b _ => ?_
    rw [(book.slots b.visit).located, (book.slots b.visit).responsible,
      (book.slots b.visit).notConflicted]
    exact and_assoc
  rw [← rd]
  cases (run h).covers (m.map Binding.visit) <;> cases (run h).ready (m.map Binding.visit) <;>
    decide

theorem accounts (env : HostEnv Unit) (store : Store Unit) {H : Host} {h : List (Event UInt64)}
    (rep : H.Represents h) (m : List Binding) :
    Accounts compiled.module env store H m 1 (H.keys ++ H.fresh m) (H.ok m) := by
  unfold Host.ok
  generalize H.keys ++ H.fresh m = l
  suffices all : ∀ a : Bool, Accounts compiled.module env store H m (bit a) l
      (l.foldl (fun acc b => (account 0 acc (H.slots b) (bit (m.contains b))).2) (bit a)) from
    all true
  induction l with
  | nil => intro a; rfl
  | cons b rest ih =>
    intro a
    refine ⟨fun i => ?_, ?_⟩
    · have call := call_account env store i (bit a) (H.slots b) (bit (m.contains b))
      rw [account_id i] at call
      exact call
    · rw [List.foldl_cons, account_step a (rep.valid b)]
      exact ih _

theorem surveys (env : HostEnv Unit) (store : Store Unit) {H : Host} {h : List (Event UInt64)}
    (rep : H.Represents h) (r : Binding) :
    Surveys compiled.module env store H r (0, 0, 0) H.keys (H.surveyFold r) := by
  unfold Host.surveyFold
  suffices all : ∀ (l : List Binding) (a o g : Bool),
      Surveys compiled.module env store H r (bit a, bit o, bit g) l
        (l.foldl (fun acc k =>
          let x := survey 0 acc.1 acc.2.1 acc.2.2 (H.slots k) k.airport k.strip r.airport r.strip
          (x.disputed, x.occupied, x.held)) (bit a, bit o, bit g)) from
    all H.keys false false false
  intro l
  induction l with
  | nil => intro a o g; rfl
  | cons k rest ih =>
    intro a o g
    refine ⟨fun i => ?_, ?_⟩
    · have call := call_survey env store i (bit a) (bit o) (bit g) (H.slots k) k.airport k.strip
        r.airport r.strip
      rw [survey_step i a o g (rep.valid k) k r] at call
      simp only [survey_step 0 a o g (rep.valid k) k r]
      exact call
    · simp only [List.foldl_cons, survey_step 0 a o g (rep.valid k) k r]
      exact ih _ _ _

theorem request_calls (env : HostEnv Unit) (store : Store Unit) {H : Host}
    {h : List (Event UInt64)} (rep : H.Represents h) (r : Binding) :
    ∃ d o g, Surveys compiled.module env store H r (0, 0, 0) H.keys (d, o, g) ∧
      ∃ (st : Status) (free unheld grant : Bool), Holds h st ∧
        (free = true ↔ ¬ Occupied h r.visit.runway) ∧
        (unheld = true ↔ ¬ Held h r.visit.runway) ∧ (grant = true ↔ Grant h r.visit) ∧
        ∀ i, Returned compiled.module env store 26 [i, H.mode, H.recovered, d, o, g]
          [i, 0, st.code, bit free, bit unheld, bit grant] := by
  refine ⟨(H.surveyFold r).1, (H.surveyFold r).2.1, (H.surveyFold r).2.2, surveys env store rep r,
    (run h).authority, (run h).free r.visit.runway, (run h).unheld r.visit.runway,
    (run h).grant r.visit, (authority_spec h _).mp rfl, free_spec h _, unheld_spec h _,
    grant_spec h _, fun i => ?_⟩
  have call := call_reply env store i H.mode H.recovered (H.surveyFold r).1
    (H.surveyFold r).2.1 (H.surveyFold r).2.2
  have ans := answer_spec rep r
  simp only [Host.answer] at ans
  rw [reply_id, ans] at call
  exact call

theorem event_calls (env : HostEnv Unit) (store : Store Unit) {H : Host}
    {h : List (Event UInt64)} (rep : H.Represents h) (c : Command) :
    EventCalls compiled.module env store H h c := by
  have rep' := rep.step c
  have on : bit (H.mode == 2) = bit (run h).on := by rw [rep.mode, on_word]; rfl
  refine ⟨?_, fun i => ?_, period_means rep', fun b _ t i => ?_,
    fun b k => unstored_zero rep' k, fun b => slot_means rep' b⟩
  · cases c with
    | request r => exact request_calls env store rep r
    | reconcile m => exact ⟨accounts env store rep m, ok_means rep m⟩
    | _ => trivial
  · have call := call_period env store i H.mode H.recovered c.tag (H.named c) c.issuer c.pos
      c.xPeriod (c.okOf H)
    rw [period_id, PeriodReply.list.eq_def] at call
    simp only [period_code rep c] at call
    exact call
  · have call := call_slot env store i (bit (H.mode == 2)) b.issuer (H.slots b) c.tag c.pos
      (c.x b)
    rw [on, slot_reply i b.issuer (rep.valid b) c b] at call
    rw [on, slots_apply rep, ite_eq_left t]
    exact call

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (H : Host) (h : List (Event UInt64))
    (cmds : List Command) (rep : H.Represents h) : Calls compiled.module env store H h cmds := by
  induction cmds generalizing H h with
  | nil => exact rep
  | cons c rest ih => exact ⟨event_calls env store rep c, ih _ _ (rep.step c)⟩

/-- End to end: for every finite list of commands, the calls of a host that starts with no
stored words and stores `Host.apply` after each command meet `Calls`. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (cmds : List Command),
    Calls mod env store Host.empty [] cmds

theorem series : Series compiled.module :=
  fun env store cmds => calls_from env store Host.empty [] cmds represents_empty

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "slot", 21), (0, "period", 23), (0, "account", 24),
    (0, "survey", 25), (0, "reply", 26), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "slot" = some 21 ∧ mod.findExport "period" = some 23 ∧
    mod.findExport "account" = some 24 ∧ mod.findExport "survey" = some 25 ∧
    mod.findExport "reply" = some 26 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 27 .i64, List.replicate 23 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 29 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[24]? =
      some ⟨List.replicate 24 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 29 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 6 .i64, List.replicate 6 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! The input conditions on the host's words. -/

/-- Under `GrantsFollow` on the record, no two bindings of one physical runway hold a grant in
the host's words after any command list. -/
theorem ledger_words (cmds : List Command) (g : GrantsFollow (cmds.map Command.event))
    {b b' : Binding} (gb : ((Host.run cmds).slots b).granted = 1)
    (gb' : ((Host.run cmds).slots b').granted = 1) (same : b.visit.runway = b'.visit.runway) :
    b = b' := by
  have rep := represents_run cmds
  obtain ⟨-, -, -, -, -, -, -, -, -, -, gr⟩ := slot_means rep b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, gr'⟩ := slot_means rep b'
  exact Binding.visit_inj.mp (ledger_exclusive g (gr.mp gb) (gr'.mp gb') same)

/-- Under `RecordComplete` on the record, a recovered word 1 after a command list means that the
latest reconciliation qualified and that every movement of the traffic was listed and ready
there, or was first named after it, and then only by the tower's own transmissions or as a
movement known to the reconciliation. -/
theorem traffic_words (cmds : List Command) {traffic : List (Visit UInt64)}
    (complete : RecordComplete traffic (cmds.map Command.event))
    (r : (Host.run cmds).recovered = 1) :
    ∃ b m a, LatestRec (cmds.map Command.event) b m a ∧ Qualifies b m ∧ ∀ v ∈ traffic,
      (v ∈ m ∧ Ready b v) ∨
      ((∀ e ∈ b, ¬ Names v e) ∧ (∃ e ∈ a, Names v e) ∧
        ∀ a₁ e a₂, a = a₁ ++ e :: a₂ → Names v e →
          (∃ x, e = .move x ∧ TowerFact x.fact) ∨ Known m a₁ v) :=
  traffic_accounted complete ((period_means (represents_run cmds)).2.2.mp r)

/-! Malformed words. -/

/-- Each export on malformed words: a tag above 25 returns code 1 and the stored words, and an
operating-service word of 2, a slot flag word of 5, a transfer outcome of 3, a reconciliation's
listed word of 2, a mode word of 3, an accumulator of 2, a held word of 2, and a flag word of 7
return code 2 and the stored words, or 2 for `account` and zeros for `reply`. -/
theorem malformed (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 21 ([1, 1, 1] ++ zeroSlot.list ++ [26, 0, 0])
      ([1, 1] ++ zeroSlot.list) ∧
    Returned compiled.module env store 21 ([12, 2, 1] ++ zeroSlot.list ++ [16, 0, 0])
      ([12, 2] ++ zeroSlot.list) ∧
    Returned compiled.module env store 21
      ([3, 1, 1] ++ { zeroSlot with seen := 5 }.list ++ [15, 0, 0])
      ([3, 2] ++ { zeroSlot with seen := 5 }.list) ∧
    Returned compiled.module env store 21 ([4, 1, 1] ++ zeroSlot.list ++ [20, 2, 3])
      ([4, 2] ++ zeroSlot.list) ∧
    Returned compiled.module env store 21 ([5, 1, 1] ++ zeroSlot.list ++ [22, 0, 2])
      ([5, 2] ++ zeroSlot.list) ∧
    Returned compiled.module env store 23 ([6, 3, 0, 11] ++ zeroSlot.list ++ [0, 0, 0, 0])
      [6, 2, 3, 0] ∧
    Returned compiled.module env store 23 ([7, 2, 1, 26] ++ zeroSlot.list ++ [0, 0, 0, 0])
      [7, 1, 2, 1] ∧
    Returned compiled.module env store 24 ([8, 2] ++ zeroSlot.list ++ [0]) [8, 2] ∧
    Returned compiled.module env store 25 ([9, 0, 0, 2] ++ zeroSlot.list ++ [1, 4, 1, 4])
      [9, 2, 0, 0, 2] ∧
    Returned compiled.module env store 26 [10, 2, 1, 0, 0, 7] [10, 2, 0, 0, 0, 0] := by
  have c1 := call_slot env store 1 1 1 zeroSlot 26 0 0
  have c2 := call_slot env store 12 2 1 zeroSlot 16 0 0
  have c3 := call_slot env store 3 1 1 { zeroSlot with seen := 5 } 15 0 0
  have c4 := call_slot env store 4 1 1 zeroSlot 20 2 3
  have c5 := call_slot env store 5 1 1 zeroSlot 22 0 2
  have c6 := call_period env store 6 3 0 11 zeroSlot 0 0 0 0
  have c7 := call_period env store 7 2 1 26 zeroSlot 0 0 0 0
  have c8 := call_account env store 8 2 zeroSlot 0
  have c9 := call_survey env store 9 0 0 2 zeroSlot 1 4 1 4
  have c10 := call_reply env store 10 2 1 0 0 7
  rw [show (slot 1 1 1 zeroSlot 26 0 0).list = [1, 1] ++ zeroSlot.list by decide] at c1
  rw [show (slot 12 2 1 zeroSlot 16 0 0).list = [12, 2] ++ zeroSlot.list by decide] at c2
  rw [show (slot 3 1 1 { zeroSlot with seen := 5 } 15 0 0).list =
    [3, 2] ++ { zeroSlot with seen := 5 }.list by decide] at c3
  rw [show (slot 4 1 1 zeroSlot 20 2 3).list = [4, 2] ++ zeroSlot.list by decide] at c4
  rw [show (slot 5 1 1 zeroSlot 22 0 2).list = [5, 2] ++ zeroSlot.list by decide] at c5
  rw [show (period 6 3 0 11 zeroSlot 0 0 0 0).list = [6, 2, 3, 0] by decide] at c6
  rw [show (period 7 2 1 26 zeroSlot 0 0 0 0).list = [7, 1, 2, 1] by decide] at c7
  rw [show account 8 2 zeroSlot 0 = (8, 2) by decide] at c8
  rw [show (survey 9 0 0 2 zeroSlot 1 4 1 4).list = [9, 2, 0, 0, 2] by decide] at c9
  rw [show (reply 10 2 1 0 0 7).list = [10, 2, 0, 0, 0, 0] by decide] at c10
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩

/-! A run: resumption after a second closure with a reopened obligation. -/

namespace Resumption

/-- Ground control, position 1, issues crossings of runway 4L at point 8 of airport 1, and the
tower, position 2, handles departures from runway 13 at point 2.  A binding's words are the key,
the airport, the strip, the point, the aircraft, and the issuing position. -/
def crossing : Binding := ⟨1, 1, 4, 8, 101, 1⟩
def other : Binding := ⟨7, 1, 4, 8, 107, 1⟩
def departure : Binding := ⟨5, 1, 13, 2, 105, 2⟩
def second : Binding := ⟨6, 1, 13, 2, 106, 2⟩

/-- Service starts, ground control issues the crossing, the aircraft enters 4L, and the tower
closes and reopens with the duty open. -/
def reopened : List Command :=
  [.service .restored, .move crossing .issued, .move crossing .entered, .service .closed,
   .service .restored]

/-- A proposed departure before any reconciliation, then fresh position evidence of the crossing
and ground control's responsibility for it. -/
def checked : List Command :=
  reopened ++ [.request departure, .located crossing, .responsible crossing 1]

def reconciled : List Command := checked ++ [.reconcile [crossing]]

/-- A proposed grant to the departure, which passes, and the ledger's record of its grant. -/
def booked : List Command := reconciled ++ [.request departure, .grant departure]

/-- A proposed grant to a second crossing of 4L, and the crossing observed clear and reported
complete, which releases its duty. -/
def released : List Command :=
  booked ++ [.request other, .move crossing .clear, .move crossing .completionReport]

/-- Ground control issues the crossing again, which reopens its duty. -/
def reissued : List Command := released ++ [.move crossing .issued]

/-- A second departure is proposed, and the tower closes a second time. -/
def closedAgain : List Command := reissued ++ [.request second, .service .closed]

/-- A proposed departure while closed, the reopening, fresh evidence of the crossing, and a
reconciliation that omits the departure, which the ledger's grant keeps relevant. -/
def omitted : List Command :=
  closedAgain ++ [.request departure, .service .restored, .located crossing,
    .responsible crossing 1, .reconcile [crossing]]

/-- Fresh evidence of the departure and a reconciliation that lists both movements. -/
def resumed : List Command :=
  omitted ++ [.located departure, .responsible departure 2, .reconcile [crossing, departure]]

/-- A proposed grant to the second crossing of 4L. -/
def blocked : List Command := resumed ++ [.request other]

/-- A proposed grant to the second departure, and the release of the departure's grant. -/
def freed : List Command := blocked ++ [.request second, .release departure]

/-- The second departure again, which passes, and the ledger's record of its grant. -/
def commands : List Command := freed ++ [.request second, .grant second]

def events (cmds : List Command) : List (Event UInt64) := cmds.map Command.event

/-- The crossing's words after the evidence: issued and entered with no release, occupying 4L,
seen, located, with a responsibility, and known through its issue. -/
def crossingWords : SlotWords :=
  ⟨1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩

/-- The departure's words while the ledger holds its grant and nothing else names it. -/
def grantedWords : SlotWords := { zeroSlot with granted := 1 }

end Resumption

open Resumption in
/-- The run of `Resumption.commands`, whose record meets `GrantsRecorded`.  After the reopening
the host's words are mode 2 and recovered 0, the survey over the stored crossing returns zeros,
and `reply` returns the pending status 2 with no grant.  After the evidence, `account` over the
crossing's words returns 1 and `period` for the reconciliation returns mode 2 and recovered 1.
A request for the departure from 13 then returns status 1 and a grant, which the ledger records;
the survey of a second crossing of 4L finds the open duty, and its reply withholds the grant.
The crossing's duty is released and reopened by a new issue.  A second departure from 13 is
refused by the ledger's test, and the tower closes again with the crossing's duty open; a
request for the departure while it is closed returns status 4.  After the reopening, a
reconciliation that omits the departure fails, since `account` returns 0 on the departure's
words with the listed word 0; one that lists both movements with fresh evidence recovers the
authority.  The reopened duty keeps 4L excluded, the ledger keeps refusing 13 until the
release, and after the release the second departure is granted and recorded. -/
theorem resumption (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store Host.empty [] commands ∧ GrantsRecorded (events commands) ∧
    (Host.run reopened).mode = 2 ∧ (Host.run reopened).recovered = 0 ∧
    (Host.run reopened).surveyFold departure = (0, 0, 0) ∧
    Returned compiled.module env store 26 [101, 2, 0, 0, 0, 0] [101, 0, 2, 1, 1, 0] ∧
    Holds (events reopened) .pending ∧ ¬ Grant (events reopened) departure.visit ∧
    (Host.run checked).keys = [crossing] ∧ (Host.run checked).slots crossing = crossingWords ∧
    Returned compiled.module env store 24 ([102, 1] ++ crossingWords.list ++ [1]) [102, 1] ∧
    Returned compiled.module env store 23 ([103, 2, 0, 22] ++ zeroSlot.list ++ [0, 0, 0, 1])
      [103, 0, 2, 1] ∧
    Recovered (events reconciled) ∧ (Host.run reconciled).recovered = 1 ∧
    Returned compiled.module env store 26 [104, 2, 1, 0, 0, 0] [104, 0, 1, 1, 1, 1] ∧
    Grant (events reconciled) departure.visit ∧
    (Host.run booked).surveyFold other = (0, 1, 0) ∧
    Returned compiled.module env store 25 ([105, 0, 0, 0] ++ crossingWords.list ++ [1, 4, 1, 4])
      [105, 0, 0, 1, 0] ∧
    Returned compiled.module env store 26 [106, 2, 1, 0, 1, 0] [106, 0, 1, 0, 1, 0] ∧
    Occupied (events booked) other.visit.runway ∧ ¬ Grant (events booked) other.visit ∧
    ¬ Obligated (events released) crossing.visit ∧ Obligated (events reissued) crossing.visit ∧
    (Host.run reissued).surveyFold second = (0, 0, 1) ∧
    Returned compiled.module env store 26 [107, 2, 1, 0, 0, 1] [107, 0, 1, 1, 0, 0] ∧
    Held (events reissued) second.visit.runway ∧ ¬ Grant (events reissued) second.visit ∧
    (Host.run closedAgain).mode = 0 ∧ Obligated (events closedAgain) crossing.visit ∧
    (Host.run closedAgain).surveyFold departure = (0, 0, 1) ∧
    Returned compiled.module env store 26 [108, 0, 0, 0, 0, 1] [108, 0, 4, 1, 0, 0] ∧
    Holds (events closedAgain) .closed ∧
    (Host.run omitted).slots departure = grantedWords ∧
    Returned compiled.module env store 24 ([109, 1] ++ grantedWords.list ++ [0]) [109, 0] ∧
    (Host.run omitted).recovered = 0 ∧ ¬ Recovered (events omitted) ∧
    Relevant (events omitted) departure.visit ∧
    (Host.run resumed).recovered = 1 ∧ Recovered (events resumed) ∧
    (Host.run resumed).surveyFold other = (0, 1, 0) ∧
    Occupied (events resumed) other.visit.runway ∧ ¬ Grant (events resumed) other.visit ∧
    (Host.run blocked).surveyFold second = (0, 0, 1) ∧ ¬ Grant (events blocked) second.visit ∧
    (Host.run freed).surveyFold second = (0, 0, 0) ∧ Grant (events freed) second.visit := by
  have c101 := call_reply env store 101 2 0 0 0 0
  have c102 := call_account env store 102 1 crossingWords 1
  have c103 := call_period env store 103 2 0 22 zeroSlot 0 0 0 1
  have c104 := call_reply env store 104 2 1 0 0 0
  have c105 := call_survey env store 105 0 0 0 crossingWords 1 4 1 4
  have c106 := call_reply env store 106 2 1 0 1 0
  have c107 := call_reply env store 107 2 1 0 0 1
  have c108 := call_reply env store 108 0 0 0 0 1
  have c109 := call_account env store 109 1 grantedWords 0
  rw [show (reply 101 2 0 0 0 0).list = [101, 0, 2, 1, 1, 0] by decide] at c101
  rw [show account 102 1 crossingWords 1 = (102, 1) by decide] at c102
  rw [show (period 103 2 0 22 zeroSlot 0 0 0 1).list = [103, 0, 2, 1] by decide] at c103
  rw [show (reply 104 2 1 0 0 0).list = [104, 0, 1, 1, 1, 1] by decide] at c104
  rw [show (survey 105 0 0 0 crossingWords 1 4 1 4).list = [105, 0, 0, 1, 0] by decide] at c105
  rw [show (reply 106 2 1 0 1 0).list = [106, 0, 1, 0, 1, 0] by decide] at c106
  rw [show (reply 107 2 1 0 0 1).list = [107, 0, 1, 1, 0, 0] by decide] at c107
  rw [show (reply 108 0 0 0 0 1).list = [108, 0, 4, 1, 0, 0] by decide] at c108
  rw [show account 109 1 grantedWords 0 = (109, 0) by decide] at c109
  refine ⟨series env store commands, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, c101, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, c102, c103, by decide +kernel, by decide +kernel, c104, by decide +kernel,
    by decide +kernel, c105, c106, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, c107, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, c108, by decide +kernel,
    by decide +kernel, c109, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms ledger_words
#print axioms traffic_words
#print axioms call_slot
#print axioms call_period
#print axioms call_account
#print axioms call_survey
#print axioms call_reply
#print axioms behavior
#print axioms series
#print axioms interface
#print axioms malformed
#print axioms resumption

end Demos.ATC.Tower
