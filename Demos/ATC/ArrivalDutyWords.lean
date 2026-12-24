module

@[expose] public section

/-! The word interface of the arrival duties.  A fact word is 0 unknown, 1 established, 2
excluded, and 3 conflicting.  A category word is 1 through 9 for A through I.  A judgment word is
1 met, 2 failed, 3 pending, 4 unknown, 5 inconsistent, and 6 not applicable, and 0 is the invalid
reply: every result of a call is 0 exactly when some argument word is malformed.

* `trigger` judges one advisory trigger: 1 when the advisory is required, 6 when not, 4 unknown,
  and 5 inconsistent; its reply is an applicability, the input of `advisory`, and no duty's
  judgment.
* `advisory` judges the four items of the advisory under a trigger's judgment.
* `separation` judges the radar method, the interval method, and the duty of 3-10-4(c).  A
  method's 2 says that this method does not establish the separation, and only the duty's reply
  judges the duty.
* `visual` judges the instructions and the traffic advisories of 3-10-4(a).
* `wind` judges the runway, the wind direction, and the wind velocity of 3-10-5(g).
* `assist` judges the assistance of 3-10-8. -/

namespace Demos.ATC.ArrivalDuty.Words

/-- Both facts. -/
def fand (a b : UInt64) : UInt64 :=
  if a == 2 || b == 2 then 2 else if a == 3 || b == 3 then 3
  else if a == 0 || b == 0 then 0 else 1

/-- Either fact. -/
def forW (a b : UInt64) : UInt64 :=
  if a == 1 || b == 1 then 1 else if a == 3 || b == 3 then 3
  else if a == 0 || b == 0 then 0 else 2

def bitFact (b : Bool) : UInt64 := if b then 1 else 2

/-- A communication duty: required `r`, given `d`, record complete `c`, opportunity closed `l`. -/
def comm (r d c l : UInt64) : UInt64 :=
  if r == 2 then 6
  else if r == 1 && d == 1 then 1
  else if r == 1 && d == 2 && l == 2 then 3
  else if r == 1 && d == 2 && l == 1 && c == 1 then 2
  else if r == 1 && d == 2 && l == 1 && c == 2 then 4
  else if r == 3 || d == 3 || c == 3 || l == 3 then 5 else 4

/-- The judgment of a trigger from the conjunction of its conditions. -/
def appCode (x : UInt64) : UInt64 :=
  if x == 1 then 1 else if x == 2 then 6 else if x == 3 then 5 else 4

def catOk (w : UInt64) : Bool := 1 ≤ w && w ≤ 9

/-- Followers B through I behind A, B, or D; E through I behind C; I behind E. -/
def listedW (f l : UInt64) : Bool :=
  ((l == 1 || l == 2 || l == 4) && 2 ≤ f && f ≤ 9) || (l == 3 && 5 ≤ f && f ≤ 9) ||
    (l == 5 && f == 9)

def requiredW (f l : UInt64) : UInt64 :=
  if listedW f l then (if l == 1 then 180 else 120) else 0

def crossingLeaderW (l : UInt64) : Bool := l ≤ 5

def vfrPairW (f l : UInt64) : Bool := l ≤ 4 || (l == 5 && f == 9)

/-- Same runway (relation 1), other (3), unknown (0), or parallel (2) with the separation `gap`
in feet when `known` is 1. -/
def nearW (rel gap known : UInt64) : UInt64 :=
  if rel == 1 then 1 else if rel == 3 then 2
  else if rel == 2 && known == 1 then (if gap < 2500 then 1 else 2) else 0

def triggerOk (t f l a b c : UInt64) : Bool :=
  catOk f && catOk l &&
    (if t == 1 then a ≤ 3 && c ≤ 1 && (a == 2 || (b == 0 && c == 0)) && (c == 1 || b == 0)
    else if t == 2 then a ≤ 3 && b ≤ 3 && c ≤ 3
    else if t == 3 then a ≤ 3 && b ≤ 3 && c == 0 else false)

/-- Trigger `t` (1 same or close runway, 2 crossing behind a departure, 3 VFR crossing) for the
follower `f` behind the leader `l`, with the trigger's words `a`, `b`, `c`. -/
def trigger (t f l a b c : UInt64) : UInt64 :=
  if !triggerOk t f l a b c then 0
  else appCode (if t == 1 then fand (bitFact (listedW f l)) (nearW a b c)
    else if t == 2 then fand (bitFact (crossingLeaderW l)) (fand a (fand b c))
    else fand (bitFact (vfrPairW f l)) (fand a b))

/-- A trigger's judgment as a fact. -/
def appFact (app : UInt64) : UInt64 :=
  if app == 1 then 1 else if app == 6 then 2 else if app == 5 then 3 else 0

def advisoryOk (app to about caution position altitude direction known complete closed : UInt64) :
    Bool :=
  (app == 1 || app == 4 || app == 5 || app == 6) && to ≤ 3 && about ≤ 3 && caution ≤ 3 &&
    position ≤ 3 && altitude ≤ 3 && direction ≤ 3 && known ≤ 3 && complete ≤ 3 && closed ≤ 3

/-- The four items of the advisory: caution, position, altitude, and direction. -/
def advisory (app to about caution position altitude direction known complete closed : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if !advisoryOk app to about caution position altitude direction known complete closed then
    (0, 0, 0, 0)
  else
    let a := appFact app
    (comm a (fand to (fand about caution)) complete closed,
      comm a (fand to (fand about position)) complete closed,
      comm (fand a known) (fand to (fand about altitude)) complete closed,
      comm a (fand to (fand about direction)) complete closed)

def radarW (a r l : UInt64) : UInt64 :=
  if a == 2 then 6
  else if a == 1 && r == 1 then 1
  else if a == 1 && r == 2 && l == 2 then 3
  else if a == 1 && r == 2 && l == 1 then 2
  else if a == 3 || r == 3 || l == 3 then 5 else 4

/-- The interval test for the required interval `req` (0 for none) and the range `[lo, hi]` when
`timed` is 1. -/
def ivW (req timed lo hi : UInt64) : UInt64 :=
  if req == 0 then 6 else if timed == 0 then 4 else if req ≤ lo then 1
  else if hi < req then 2 else 4

def intervalW (a iv : UInt64) : UInt64 :=
  if a == 2 then 6 else if a == 1 then iv else if iv == 6 then 6 else if a == 3 then 5 else 4

def dutyW (a r l iv : UInt64) : UInt64 :=
  if a == 2 then 6
  else if a == 1 && (r == 1 || iv == 1) then 1
  else if a == 1 && r == 2 && iv == 4 then 4
  else if a == 1 && r == 2 && iv != 1 && iv != 4 && l == 2 then 3
  else if a == 1 && r == 2 && iv != 1 && iv != 4 && l == 1 then 2
  else if a == 3 || r == 3 || l == 3 then 5 else 4

def separationOk (applies radar closed f l timed lo hi : UInt64) : Bool :=
  applies ≤ 3 && radar ≤ 3 && closed ≤ 3 && catOk f && catOk l && timed ≤ 1 &&
    (if timed == 0 then lo == 0 && hi == 0 else lo ≤ hi)

/-- The radar method, the interval method, and the duty of 3-10-4(c). -/
def separation (applies radar closed f l timed lo hi : UInt64) : UInt64 × UInt64 × UInt64 :=
  if !separationOk applies radar closed f l timed lo hi then (0, 0, 0)
  else
    let iv := ivW (requiredW f l) timed lo hi
    (radarW applies radar closed, intervalW applies iv, dutyW applies radar closed iv)

/-- The instructions and the traffic advisories of 3-10-4(a). -/
def visual (applies instructions advisories complete closed : UInt64) : UInt64 × UInt64 :=
  if !(applies ≤ 3 && instructions ≤ 3 && advisories ≤ 3 && complete ≤ 3 && closed ≤ 3) then
    (0, 0)
  else (comm applies instructions complete closed, comm applies advisories complete closed)

/-- Kinds 1 through 5 are the listed clearances, 6 continue, 7 another instruction, 0 unknown. -/
def listedKind (k : UInt64) : UInt64 := if k == 0 then 0 else if k ≤ 5 then 1 else 2

def windOk (military kind addressed runway direction velocity calm counts complete : UInt64) :
    Bool :=
  military ≤ 3 && kind ≤ 7 && addressed ≤ 3 && runway ≤ 3 && direction ≤ 3 && velocity ≤ 3 &&
    calm ≤ 3 && counts ≤ 3 && complete ≤ 3

/-- The runway, the wind direction, and the wind velocity of 3-10-5(g). -/
def wind (military kind addressed runway direction velocity calm counts complete : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  if !windOk military kind addressed runway direction velocity calm counts complete then (0, 0, 0)
  else
    let r := fand military (fand (listedKind kind) addressed)
    let cw := fand calm counts
    (comm r runway complete 1, comm r (forW direction cw) complete 1,
      comm r (forW velocity cw) complete 1)

def assistW (w e p l : UInt64) : UInt64 :=
  if w == 2 then 6
  else if w == 1 && e == 1 && p == 1 then 1
  else if w == 1 && l == 2 && (e == 2 || p == 2) then 3
  else if w == 1 && l == 1 && e == 1 && p == 2 then 2
  else if w == 1 && l == 1 && e == 2 then 4
  else if w == 3 || e == 3 || p == 3 || l == 3 then 5 else 4

/-- The assistance of 3-10-8; the apparent violation is checked and excuses nothing. -/
def assist (withholding extent provided closed violation : UInt64) : UInt64 :=
  if !(withholding ≤ 3 && extent ≤ 3 && provided ≤ 3 && closed ≤ 3 && violation ≤ 3) then 0
  else assistW withholding extent provided closed

end Demos.ATC.ArrivalDuty.Words
