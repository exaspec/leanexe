module

@[expose] public section

/-! The word interface of the takeoff weather tests.  A Boolean word is 0 false or 1 true.  A part
word is 91, 121, 125, 129, or 135 for `scope`, and 121, 129, or 135, the parts that 91.175(f)(4)
names, for `obstacle`, which answers 0 for any other word.  A source word is 1 the National
Weather Service, 2 a source that it approved, 3 a source that the Administrator approved, or 4
another source.  Visibility is in eighths of a statute mile and runway visual range in feet, both
as any word.  A test answers 1
met (or applies), 2 failed (or does not apply), and 0 when some word is malformed, every finite
code being checked whether or not the provision reads it.  The runway visual range table answers
6 for a value without a row.  Each test presupposes its provision's scope, and the source of a
report is the separate test `source`, as the documentation of `Demos.ATC.TakeoffWeather`
states. -/

namespace Demos.ATC.TakeoffWeather.Words

def bitOk (w : UInt64) : Bool := w ≤ 1

def answer (b : Bool) : UInt64 := if b then 1 else 2

def partOk (w : UInt64) : Bool := w == 91 || w == 121 || w == 125 || w == 129 || w == 135

/-- The scope of 91.175(f): selector 1 for (f)(1) through (3) and 2 for (f)(4). -/
def scope (sel part ifr civil : UInt64) : UInt64 :=
  if !((sel == 1 || sel == 2) && partOk part && bitOk ifr && bitOk civil) then 0
  else answer ((if sel == 1 then part == 121 || part == 125 || part == 129 || part == 135
    else part == 121 || part == 129 || part == 135) && ifr == 1 && civil == 1)

/-- 91.175(f)(1) and (2). -/
def minima (prescribed meets authorized helicopter engines visibility : UInt64) : UInt64 :=
  if !(bitOk prescribed && bitOk meets && bitOk authorized && bitOk helicopter) then 0
  else if prescribed == 1 then answer (meets == 1 || authorized == 1)
  else answer ((if helicopter == 1 || 2 < engines then 4 else 8) ≤ visibility)

/-- 91.175(f)(3). -/
def departure (published uses assigned : UInt64) : UInt64 :=
  if !(bitOk published && bitOk uses && bitOk assigned) then 0
  else answer (published == 0 || uses == 1 || assigned == 1)

/-- 91.175(f)(4) for part 121, 129, or 135. -/
def obstacle (part procedure subpartI homeState assigned : UInt64) : UInt64 :=
  if !((part == 121 || part == 129 || part == 135) && bitOk procedure && bitOk subpartI &&
      bitOk homeState && bitOk assigned) then 0
  else answer (procedure == 1 && (if part == 129 then homeState == 1 else subpartI == 1))

/-- The scope of the conversion of 91.175(h). -/
def conversion (prescribed reported categoryII : UInt64) : UInt64 :=
  if !(bitOk prescribed && bitOk reported && bitOk categoryII) then 0
  else answer (prescribed == 1 && reported == 0 && categoryII == 0)

/-- The ground visibility of a row of the table of 91.175(h), and 0 without a row. -/
def rvrVisibility (rvr : UInt64) : UInt64 :=
  if rvr == 1600 then 2 else if rvr == 2400 then 4 else if rvr == 3200 then 5
  else if rvr == 4000 then 6 else if rvr == 4500 then 7 else if rvr == 5000 then 8
  else if rvr == 6000 then 10 else 0

/-- The table of 91.175(h): 1 and the visibility for a runway visual range with a row, and 6 and 0
without one. -/
def rvrRow (rvr : UInt64) : UInt64 × UInt64 :=
  if rvrVisibility rvr == 0 then (6, 0) else (1, rvrVisibility rvr)

/-- The measured ground visibility against the converted minimum: 1 met, 2 failed, and 6 for a
runway visual range without a row. -/
def visibility (rvr measured : UInt64) : UInt64 :=
  if rvrVisibility rvr == 0 then 6 else answer (rvrVisibility rvr ≤ measured)

/-- 121.651(a). -/
def weather121 (specified meetsSpecs meetsParts cleared : UInt64) : UInt64 :=
  if !(bitOk specified && bitOk meetsSpecs && bitOk meetsParts && bitOk cleared) then 0
  else answer (if specified == 1 then meetsSpecs == 1 else meetsParts == 1)

/-- 125.381(a)(1). -/
def weather125 (meetsSpecs cleared : UInt64) : UInt64 :=
  if !(bitOk meetsSpecs && bitOk cleared) then 0 else answer (meetsSpecs == 1)

/-- The source of 121.651(a) and 135.225(a)(1). -/
def source (s : UInt64) : UInt64 :=
  if !(1 ≤ s && s ≤ 4) then 0 else answer (s ≤ 3)

/-- 135.225(i). -/
def straightIn (authorized atOrAbove unrestricted wind facilities approved : UInt64) : UInt64 :=
  if !(bitOk authorized && bitOk atOrAbove && bitOk unrestricted && bitOk wind &&
      bitOk facilities && bitOk approved) then 0
  else answer (authorized == 1 && atOrAbove == 1 && unrestricted == 1 && wind == 1 &&
    facilities == 1 && approved == 1)

/-- 135.225(g) and (h) with the alternative of (i). -/
def takeoff135 (prescribed meetsSelected authorized atOrAbove unrestricted wind facilities
    approved : UInt64) : UInt64 :=
  if !(bitOk prescribed && bitOk meetsSelected && bitOk authorized && bitOk atOrAbove &&
      bitOk unrestricted && bitOk wind && bitOk facilities && bitOk approved) then 0
  else if prescribed == 1 then answer (meetsSelected == 1)
  else answer (meetsSelected == 1 || (authorized == 1 && atOrAbove == 1 && unrestricted == 1 &&
    wind == 1 && facilities == 1 && approved == 1))

end Demos.ATC.TakeoffWeather.Words
