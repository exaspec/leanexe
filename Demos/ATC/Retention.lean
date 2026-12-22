module

public import Demos.ATC.RetentionSpec

@[expose] public section

/-! The retention row on 64-bit words.  `retention` takes ten words in host order and returns a
findings word and a disposition word.

* `kind`: the class of 139.301(b), 1 to 10.
* `facts`: bit 0 an air carrier aircraft, bit 1 a ground vehicle, and bit 2 a pedestrian (class 7
  only); bit 3 after June 9, 2004 (classes 6 and 7); bit 4 required mitigations (class 9).
* `held`: the record is maintained in the authorized manner, with 0 unknown, 1 yes, 2 no, and 3
  inconsistent.
* `content`: the record holds the description and date of 139.329(f), with the same codes, and 0
  when no rule of 139.329(f) applies.
* `primary` and `primaryCount`: the clock of the class (for class 9 the hazard risk analysis),
  with status 0 unknown, 1 running, 2 elapsed with the count of complete intervals, and 3
  inconsistent.  The count is 0 unless the status is 2, and both words are 0 when the class rule
  does not apply.
* `secondary` and `secondaryCount`: the access clock of 139.329(f)(1), the event clock of
  139.329(f)(2), or the class 9 mitigation clock, with the same codes, and both 0 when no rule
  reads it.
* `request`: a request under 139.301(a), with 0 none, 1 not yet answered, 2 furnished in the
  authorized manner, 3 refused or furnished otherwise, 4 unknown, and 5 inconsistent.
* `inventory`: 0 not known to be complete, 1 complete, and 2 complete with another duty that
  requires retention.

The findings word holds one code in each three bits: bits 0 to 2 the class rule, 3 to 5 the
content of 139.329(f)(1), 6 to 8 its term, 9 to 11 the content of 139.329(f)(2), 12 to 14 its
term, and 15 to 17 the request under 139.301(a).

| Code | Finding |
|---:|---|
| 0 | not applicable |
| 1 | met |
| 2 | pending: the term runs and the record is maintained, or a request is not yet answered |
| 3 | elapsed: the minimum term has ended |
| 4 | failed |
| 5 | unknown |
| 6 | inconsistent |

The disposition word holds bit 0, some applicable term runs on the evidence of a clock or a duty
outside these rules requires retention; bit 1, some applicable term is undetermined, with an
unknown clock and no clock known to run or contradictory; bit 2, some applicable term reads a
contradictory clock; bit 3, the inventory is not known to be complete; and bit 4, none of these,
so that the minimum terms of every listed duty have ended.  Bit 4 grants no
permission to discard the record.  Words outside these ranges, facts that the class does not
define, and clock or content words that no applicable rule reads give findings 0 and disposition
0.  Every valid row has a nonzero disposition.  No count is added to or multiplied, so no word
wraps. -/

namespace Demos.ATC.Retention

/-- The term of the class rule, in complete intervals. -/
def classMonths (kind : UInt64) : UInt64 :=
  if kind == 1 || kind == 2 || kind == 6 then 24 else if kind == 9 then 36 else 12

/-- One clock against a term: 0 ended, 1 runs, 2 unknown, 3 inconsistent. -/
def against (status count term : UInt64) : UInt64 :=
  if status == 0 then 2
  else if status == 1 then 1
  else if status == 2 then (if count < term then 1 else 0)
  else 3

/-- Two clocks of one rule, which retains the record until both terms have ended. -/
def both (a b : UInt64) : UInt64 :=
  if a == 3 || b == 3 then 3
  else if a == 1 || b == 1 then 1
  else if a == 2 || b == 2 then 2
  else 0

/-- The finding of a term from its clocks and the evidence that the record is maintained. -/
def term (s held : UInt64) : UInt64 :=
  if s == 3 then 6
  else if s == 1 then (if held == 1 then 2 else if held == 2 then 4 else if held == 0 then 5 else 6)
  else if s == 2 then 5
  else 3

/-- The finding of a content requirement. -/
def contains (e : UInt64) : UInt64 :=
  if e == 1 then 1 else if e == 2 then 4 else if e == 0 then 5 else 6

/-- The finding of a request to furnish. -/
def asked (q : UInt64) : UInt64 :=
  if q == 0 then 0 else if q == 1 then 2 else if q == 2 then 1 else if q == 3 then 4
  else if q == 4 then 5 else 6

/-- The class rule applies: every class but 7, and class 7 with an air carrier aircraft or a
ground vehicle. -/
def general (kind facts : UInt64) : Bool := kind != 7 || facts &&& 3 != 0

/-- 139.329(f)(1) applies. -/
def training (kind facts : UInt64) : Bool := kind == 6 && facts &&& 8 != 0

def reported (kind facts : UInt64) : Bool := kind == 7 && facts &&& 7 != 0

def incident (kind facts : UInt64) : Bool := facts &&& 8 != 0 && reported kind facts

/-- The class 9 rule reads the mitigation clock. -/
def mitigated (kind facts : UInt64) : Bool := kind == 9 && facts &&& 16 != 0

/-- The facts bits that a class defines. -/
def allowed (kind : UInt64) : UInt64 :=
  if kind == 6 then 8 else if kind == 7 then 15 else if kind == 9 then 16 else 0

/-- The words describe a canonical row. -/
def wellFormed (kind facts held content primary primaryCount secondary secondaryCount request
    inventory : UInt64) : Bool :=
  1 ≤ kind && kind ≤ 10 && facts ≤ 31 && facts &&& allowed kind == facts && held ≤ 3 &&
    content ≤ 3 && (training kind facts || reported kind facts || content == 0) &&
    primary ≤ 3 && (primary == 2 || primaryCount == 0) &&
    (general kind facts || (primary == 0 && primaryCount == 0)) &&
    secondary ≤ 3 && (secondary == 2 || secondaryCount == 0) &&
    (training kind facts || incident kind facts || mitigated kind facts ||
      (secondary == 0 && secondaryCount == 0)) &&
    request ≤ 5 && inventory ≤ 2

/-- The finding of the class rule. -/
def classFinding (kind facts held primary primaryCount secondary secondaryCount : UInt64) :
    UInt64 :=
  if general kind facts then
    term (both (against primary primaryCount (classMonths kind))
      (if mitigated kind facts then against secondary secondaryCount 12 else 0)) held
  else 0

/-- The disposition word from its four conditions. -/
def disposition (retain unknown inconsistent incomplete : Bool) : UInt64 :=
  (if retain then 1 else 0) + (if unknown then 2 else 0) + (if inconsistent then 4 else 0) +
    (if incomplete then 8 else 0) +
    (if retain || unknown || inconsistent || incomplete then 0 else 16)

/-- One row: the findings word and the disposition word, or 0 and 0 for malformed words. -/
def retention (kind facts held content primary primaryCount secondary secondaryCount request
    inventory : UInt64) : UInt64 × UInt64 :=
  if wellFormed kind facts held content primary primaryCount secondary secondaryCount request
      inventory then
    let g := general kind facts
    let t := training kind facts
    let i := incident kind facts
    let ga := against primary primaryCount (classMonths kind)
    let gb := if mitigated kind facts then against secondary secondaryCount 12 else 0
    let ta := against secondary secondaryCount 24
    let ia := against secondary secondaryCount 12
    let gf := classFinding kind facts held primary primaryCount secondary secondaryCount
    let tc := if t then contains content else 0
    let tt := if t then term ta held else 0
    let ic := if reported kind facts then contains content else 0
    let it := if i then term ia held else 0
    (gf + 8 * tc + 64 * tt + 512 * ic + 4096 * it + 32768 * asked request,
      disposition (g && (ga == 1 || gb == 1) || t && ta == 1 || i && ia == 1 || inventory == 2)
        (g && both ga gb == 2 || t && ta == 2 || i && ia == 2)
        (g && (ga == 3 || gb == 3) || t && ta == 3 || i && ia == 3) (inventory == 0))
  else (0, 0)

/-! The words of a typed row. -/

def Kind.code : Kind → UInt64
  | .personnel => 1
  | .rescue => 2
  | .fuelInspection => 3
  | .fuelTraining => 4
  | .selfInspection => 5
  | .access => 6
  | .incident => 7
  | .condition => 8
  | .risk => 9
  | .communication => 10

def Facts.bits (f : Facts) : UInt64 :=
  (if f.aircraft then 1 else 0) + (if f.vehicle then 2 else 0) + (if f.pedestrian then 4 else 0) +
    (if f.recent then 8 else 0) + (if f.mitigations then 16 else 0)

def Evidence.code : Evidence → UInt64
  | .unknown => 0
  | .yes => 1
  | .no => 2
  | .inconsistent => 3

def Clock.status : Clock → UInt64
  | .unknown => 0
  | .running => 1
  | .elapsed _ => 2
  | .inconsistent => 3

def Clock.count : Clock → UInt64
  | .elapsed n => n
  | _ => 0

def Request.code : Request → UInt64
  | .absent => 0
  | .outstanding => 1
  | .furnished => 2
  | .refused => 3
  | .unknown => 4
  | .inconsistent => 5

def Inventory.code : Inventory → UInt64
  | .incomplete => 0
  | .complete => 1
  | .other => 2

def Finding.code : Finding → UInt64
  | .notApplicable => 0
  | .met => 1
  | .pending => 2
  | .elapsed => 3
  | .failed => 4
  | .unknown => 5
  | .inconsistent => 6

/-- The words of a row in host order. -/
def Row.words (r : Row) : List UInt64 :=
  [r.kind.code, r.facts.bits, r.held.code, r.content.code, r.primary.status, r.primary.count,
    r.secondary.status, r.secondary.count, r.request.code, r.inventory.code]

/-- The call on the words of a row. -/
def Row.call (r : Row) : UInt64 × UInt64 :=
  retention r.kind.code r.facts.bits r.held.code r.content.code r.primary.status r.primary.count
    r.secondary.status r.secondary.count r.request.code r.inventory.code

/-- The findings word that the specification gives a row. -/
def Row.findings (r : Row) : UInt64 :=
  (finding r .general).code + 8 * (finding r .trainingContent).code +
    64 * (finding r .trainingTerm).code + 512 * (finding r .incidentContent).code +
    4096 * (finding r .incidentTerm).code + 32768 * (finding r .furnish).code

/-- The disposition word that the specification gives a row. -/
def Row.disposition (r : Row) : UInt64 :=
  (if Retain r then 1 else 0) + (if Undetermined r then 2 else 0) +
    (if Contradictory r then 4 else 0) + (if Incomplete r then 8 else 0) +
    (if TermsEnded r then 16 else 0)

end Demos.ATC.Retention
