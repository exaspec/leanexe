module

@[expose] public section

/-! The word interface of the convoy monitor.  The state of a visit is four words: twelve flags of
the project duty and the runway (`Duty`), twelve flags of authority and the safety area
(`Authority`), and the airport and strip of the runway whose work covers the visit, both 0 when
no coverage is in force.  A runway is a pair of words, its airport and its strip.  The exports
take and return only words:

* `observe` applies one fact of a stream to the state of one visit,
* `findings` reads the criteria of a state, and `details` reads the remaining flags and the
  covering runway,
* `start`, `tally`, and `verdict` fold the states of a roster into the verdicts of known occupancy
  and of the unresolved-member criterion. -/

namespace Demos.ATC.Convoy.Words

structure Duty where
  opened : Bool
  entered : Bool
  clear : Bool
  completed : Bool
  cancelled : Bool
  acknowledged : Bool
  stopped : Bool
  reported : Bool
  occupied : Bool
  site : Bool
  crossed : Bool
  malformed : Bool
  deriving DecidableEq, Repr

structure Authority where
  inArea : Bool
  radio : Bool
  working : Bool
  covered : Bool
  closed : Bool
  transit : Bool
  agreement : Bool
  areaAgreement : Bool
  prior : Bool
  conflict : Bool
  premature : Bool
  areaConflict : Bool
  deriving DecidableEq, Repr

structure State where
  duty : Duty
  authority : Authority
  coverAirport : UInt64
  coverStrip : UInt64
  deriving DecidableEq, Repr

def packDuty (d : Duty) : UInt64 :=
  (if d.opened then 1 else 0) + (if d.entered then 2 else 0) + (if d.clear then 4 else 0) +
  (if d.completed then 8 else 0) + (if d.cancelled then 16 else 0) +
  (if d.acknowledged then 32 else 0) + (if d.stopped then 64 else 0) +
  (if d.reported then 128 else 0) + (if d.occupied then 256 else 0) +
  (if d.site then 512 else 0) + (if d.crossed then 1024 else 0) +
  (if d.malformed then 2048 else 0)

def unpackDuty (x : UInt64) : Duty :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
   x &&& 64 != 0, x &&& 128 != 0, x &&& 256 != 0, x &&& 512 != 0, x &&& 1024 != 0,
   x &&& 2048 != 0⟩

def packAuthority (a : Authority) : UInt64 :=
  (if a.inArea then 1 else 0) + (if a.radio then 2 else 0) + (if a.working then 4 else 0) +
  (if a.covered then 8 else 0) + (if a.closed then 16 else 0) + (if a.transit then 32 else 0) +
  (if a.agreement then 64 else 0) + (if a.areaAgreement then 128 else 0) +
  (if a.prior then 256 else 0) + (if a.conflict then 512 else 0) +
  (if a.premature then 1024 else 0) + (if a.areaConflict then 2048 else 0)

def unpackAuthority (x : UInt64) : Authority :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
   x &&& 64 != 0, x &&& 128 != 0, x &&& 256 != 0, x &&& 512 != 0, x &&& 1024 != 0,
   x &&& 2048 != 0⟩

def unpack (duty authority coverAirport coverStrip : UInt64) : State :=
  ⟨unpackDuty duty, unpackAuthority authority, coverAirport, coverStrip⟩

/-- State words in range, with the covering runway 0 unless coverage is in force. -/
def valid (duty authority coverAirport coverStrip : UInt64) : Bool :=
  duty < 4096 && authority < 4096 &&
    ((unpackAuthority authority).covered || (coverAirport == 0 && coverStrip == 0))

/-- Tags 1 to 27; the tags of facts that name a runway take its two words, and the others take
two zeros. -/
def takesRunway (tag : UInt64) : Bool :=
  tag == 1 || tag == 7 || tag == 8 || tag == 9 || (11 ≤ tag && tag ≤ 14)

def tagOk (tag a s : UInt64) : Bool :=
  1 ≤ tag && tag ≤ 27 && (takesRunway tag || (a == 0 && s == 0))

/-- The issued-movement flags after an issued instruction or an entry: a new opening. -/
def openDuty (d : Duty) (entered : Bool) : Duty :=
  { d with
    opened := true, entered := entered, clear := false, completed := false,
    cancelled := false, acknowledged := false, stopped := false, reported := false }

def authorized (a : Authority) : Bool :=
  a.transit || a.working || (a.closed && a.agreement) || a.covered

/-- One fact of the visit on runway `(ra, rs)` with a previous runway when `pred`. -/
def advance (ra rs : UInt64) (pred : Bool) (s : State) (tag xa xs : UInt64) : State :=
  let d := s.duty
  let a := s.authority
  let same := xa == ra && xs == rs
  if tag == 1 then
    if same then
      { s with
        duty := openDuty d d.entered,
        authority := { a with
          transit := a.transit || !pred || a.prior,
          premature := a.premature || (pred && !a.prior) } }
    else s
  else if tag == 3 then
    { s with duty := { d with cancelled := true }, authority := { a with transit := false } }
  else if tag == 4 then { s with duty := { d with acknowledged := d.acknowledged || d.cancelled } }
  else if tag == 5 then { s with authority := { a with transit := false } }
  else if tag == 7 then (if same then { s with authority := { a with working := true } } else s)
  else if tag == 8 then
    let a1 := if same then { a with working := false } else a
    if a.covered && xa == s.coverAirport && xs == s.coverStrip then
      { s with authority := { a1 with covered := false }, coverAirport := 0, coverStrip := 0 }
    else { s with authority := a1 }
  else if tag == 9 then
    { s with authority := { a with covered := true }, coverAirport := xa, coverStrip := xs }
  else if tag == 10 then
    { s with authority := { a with covered := false }, coverAirport := 0, coverStrip := 0 }
  else if tag == 11 then (if same then { s with authority := { a with closed := true } } else s)
  else if tag == 12 then (if same then { s with authority := { a with closed := false } } else s)
  else if tag == 13 then (if same then { s with authority := { a with agreement := true } } else s)
  else if tag == 14 then
    (if same then { s with authority := { a with areaAgreement := true } } else s)
  else if tag == 15 then { s with authority := { a with radio := true } }
  else if tag == 16 then { s with authority := { a with radio := false } }
  else if tag == 17 then { s with authority := { a with prior := true } }
  else if tag == 19 then
    { s with
      duty := { openDuty d true with occupied := true },
      authority := { a with conflict := a.conflict || !authorized a } }
  else if tag == 20 then
    { s with
      duty := { d with
        clear := true, occupied := false, crossed := d.crossed || d.occupied,
        malformed := d.malformed || !d.occupied },
      authority := { a with transit := false } }
  else if tag == 21 then { s with duty := { d with stopped := d.stopped || d.acknowledged } }
  else if tag == 22 then
    { s with authority := { a with
      inArea := true, areaConflict := a.areaConflict || !(a.areaAgreement && a.radio) } }
  else if tag == 23 then { s with authority := { a with inArea := false } }
  else if tag == 24 then { s with duty := { d with site := true } }
  else if tag == 25 then { s with duty := { d with site := false } }
  else if tag == 26 then { s with duty := { d with completed := d.completed || d.clear } }
  else if tag == 27 then { s with duty := { d with reported := d.reported || d.stopped } }
  else s

/-- One call for the visit with key `key` on runway `(ra, rs)`, with `pred` 1 when the route has a
previous runway.  The results are the four state words and a reply: 0 for refused words, with the
state unchanged; 2 for a fact of another visit, with the state unchanged; 3 when the record is
malformed; and 1 otherwise.  Refused words are a `pred` above 1, state words out of range or with
a covering runway that no coverage holds, a tag outside 1 to 27, and nonzero runway words for a
tag that names no runway. -/
def observe (key ra rs pred duty authority coverAirport coverStrip subject tag xa xs : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if pred > 1 || !valid duty authority coverAirport coverStrip || !tagOk tag xa xs then
    (duty, authority, coverAirport, coverStrip, 0)
  else if subject != key then (duty, authority, coverAirport, coverStrip, 2)
  else
    let t := advance ra rs (pred == 1) (unpack duty authority coverAirport coverStrip) tag xa xs
    (packDuty t.duty, packAuthority t.authority, t.coverAirport, t.coverStrip,
      if t.duty.malformed then 3 else 1)

def bit (b : Bool) : UInt64 := if b then 1 else 0

def unresolved (d : Duty) : Bool := d.opened && !(d.completed || (!d.entered && d.reported))

def unpermitted (s : State) : Bool :=
  s.authority.inArea && !(s.authority.areaAgreement && s.authority.radio)

def outstanding (s : State) : Bool :=
  unresolved s.duty || s.authority.working || (s.authority.closed && s.authority.agreement) ||
    s.authority.covered || unpermitted s

/-- The criteria of a state, in this order: 1 for valid words, then 1 or 0 for occupancy by an
entry, an active emergency site, the open project duty, work in force on this runway, coverage
in force, a present authorization to enter, a premature instruction, a conflict at an entry,
presence in the safety area, unpermitted presence there, a conflict at an entry into it, a
completed crossing, a malformed record, and the unresolved-member criterion.  Words that `valid`
refuses give fifteen zeros. -/
def findings (duty authority coverAirport coverStrip : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if !valid duty authority coverAirport coverStrip then
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
  else
    let s := unpack duty authority coverAirport coverStrip
    (1, bit s.duty.occupied, bit s.duty.site, bit (unresolved s.duty), bit s.authority.working,
      bit s.authority.covered, bit (authorized s.authority), bit s.authority.premature,
      bit s.authority.conflict, bit s.authority.inArea, bit (unpermitted s),
      bit s.authority.areaConflict, bit s.duty.crossed, bit s.duty.malformed, bit (outstanding s))

/-- The remaining flags of a state, in this order: 1 for valid words, then 1 or 0 for a crossing
instruction in force, a closure of this runway, its letter of agreement, the letter of agreement
for its safety area, two-way communication, and the record of the previous crossing, and then the
airport and strip words of the runway whose work covers the visit, two zeros when no coverage is
in force.  Words that `valid` refuses give nine zeros. -/
def details (duty authority coverAirport coverStrip : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if !valid duty authority coverAirport coverStrip then (0, 0, 0, 0, 0, 0, 0, 0, 0)
  else
    let s := unpack duty authority coverAirport coverStrip
    (1, bit s.authority.transit, bit s.authority.closed, bit s.authority.agreement,
      bit s.authority.areaAgreement, bit s.authority.radio, bit s.authority.prior, s.coverAirport,
      s.coverStrip)

/-- The tally before the first listed visit: 1 for a complete roster gives three zeros, and any
other word starts doubtful. -/
def start (complete : UInt64) : UInt64 × UInt64 × UInt64 :=
  (0, 0, if complete == 1 then 0 else 1)

/-- One listed visit, with the runway words of its binding and its state words, for the verdicts
on runway `(ra, rs)`.  A nonzero tally word counts as set, and a tally word above 1 makes the
tally doubtful.  A visit of another runway changes nothing else; state words that `valid`
refuses make the tally doubtful; and a valid state adds its occupancy, its outstanding
condition, and its malformed record. -/
def tally (ra rs occupied blocked doubtful ma ms duty authority coverAirport coverStrip : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let o := occupied != 0
  let b := blocked != 0
  let d := doubtful != 0 || occupied > 1 || blocked > 1 || doubtful > 1
  if ma == ra && ms == rs then
    if valid duty authority coverAirport coverStrip then
      let s := unpack duty authority coverAirport coverStrip
      (bit (o || s.duty.occupied || s.duty.site), bit (b || outstanding s),
        bit (d || s.duty.malformed))
    else (bit o, bit b, 1)
  else (bit o, bit b, bit d)

/-- The verdicts of a tally: known occupancy 1 free, 2 occupied, 3 unknown, and the
unresolved-member criterion 1 allowed, 2 blocked, 3 unknown.  A conflicting grant needs both words
1.  A tally word above 1 gives two zeros. -/
def verdict (occupied blocked doubtful : UInt64) : UInt64 × UInt64 :=
  if occupied > 1 || blocked > 1 || doubtful > 1 then (0, 0)
  else
    (if occupied == 1 then 2 else if doubtful == 1 then 3 else 1,
     if blocked == 1 then 2 else if doubtful == 1 then 3 else 1)

end Demos.ATC.Convoy.Words
