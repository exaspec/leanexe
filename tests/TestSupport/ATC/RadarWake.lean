module

public import Demos.ATC.RadarWakeExport

@[expose] public section

/-! Cases of the radar wake module.  Each case calls a word function and compares the reply with
an expected reply.  Malformed words appear at every argument position, with words out of range,
words whose low 32 bits are valid, and the largest word, and in combinations that show the order
of the codes.  The cells of both tables are compared with the printed tables, written below as
rows of milli-NM independently of the source.  The boundary, missing, counterfactual, and
malformed cases are compared with the replies that each case intends.  Every combination of fact
words of the on-approach test, the notification finding, and the substitution's timing is compared
with the source functions of `Demos/ATC/RadarWake.lean` on the decoded values. -/

namespace TestSupport.ATC.RadarWake

open Demos.ATC.RadarWake

def top : UInt64 := 18446744073709551615

/-- A word whose low 32 bits are 1. -/
def high : UInt64 := 4294967297

/-- Malformed fact words: the first value out of range, a word whose low 32 bits are valid, and
the largest word. -/
def badFacts : List UInt64 := [4, high, top]

def kinds (n : Nat) : String :=
  if n = 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def line (name : String) (args results : List UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  let r := " ".intercalate (results.map toString)
  s!"atcRadarWake|{name}|{kinds results.length}|{a}|{r}|0|0"

def check {α : Type} [BEq α] [Repr α] (what : String) (expected result : α) : IO Unit := do
  unless result == expected do
    throw <| IO.userError s!"{what}: expected {repr expected}, got {repr result}"

def cellCase (t l f : UInt64) (expected : UInt64 × UInt64 × UInt64) : IO Unit := do
  check s!"cell {t} {l} {f}" expected (cell t l f)
  IO.println (line "cell" [t, l, f] [expected.1, expected.2.1, expected.2.2])

def distanceCase (t l f c lo hi : UInt64) (expected : UInt64 × UInt64 × UInt64) : IO Unit := do
  check s!"distance {t} {l} {f} {c} {lo} {hi}" expected (distance t l f c lo hi)
  IO.println (line "distance" [t, l, f, c, lo, hi] [expected.1, expected.2.1, expected.2.2])

def nowgtCase (l f c lo hi : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"nowgt {l} {f} {c} {lo} {hi}" expected (nowgt l f c lo hi)
  IO.println (line "nowgt" [l, f, c, lo, hi] [expected.1, expected.2])

def approachCase (b s p g o : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"approach {b} {s} {p} {g} {o}" expected (approach b s p g o)
  IO.println (line "approach" [b, s, p, g, o] [expected.1, expected.2])

def substituteCase (c l f m a e b : UInt64) (expected : FindingsWords × UInt64) : IO Unit := do
  check s!"substitute {c} {l} {f} {m} {a} {e} {b}" expected (substitute c l f m a e b)
  IO.println (line "substitute" [c, l, f, m, a, e, b] (expected.1.list ++ [expected.2]))

def parallelCase (l f p g c i b : UInt64) (expected : UInt64 × UInt64 × UInt64) : IO Unit := do
  check s!"parallelIE {l} {f} {p} {g} {c} {i} {b}" expected (parallelIE l f p g c i b)
  IO.println (line "parallelIE" [l, f, p, g, c, i, b] [expected.1, expected.2.1, expected.2.2])

def matchCase (a v k na nv : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"matchNotice {a} {v} {k} {na} {nv}" expected (matchNotice a v k na nv)
  IO.println (line "matchNotice" [a, v, k, na, nv] [expected.1, expected.2])

def noticeCase (n d o c : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"notice {n} {d} {o} {c}" expected (notice n d o c)
  IO.println (line "notice" [n, d, o, c] [expected.1, expected.2])

/-! ## The printed tables -/

/-- Table 5-5-1, leaders A to I by row, followers A to I by column, milli-NM, 0 empty. -/
def printed551 : List (List UInt64) :=
  [[0, 5000, 6000, 6000, 7000, 7000, 7000, 8000, 8000],
   [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 5000],
   [0, 0, 0, 0, 3500, 3500, 3500, 5000, 5000],
   [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 5000],
   [0, 0, 0, 0, 0, 0, 0, 0, 4000],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Table 5-5-2: Table 5-5-1 with (B, I), (C, I), (D, H), (D, I) at 6 NM and (F, I) at 4 NM. -/
def printed552 : List (List UInt64) :=
  [[0, 5000, 6000, 6000, 7000, 7000, 7000, 8000, 8000],
   [0, 3000, 4000, 4000, 5000, 5000, 5000, 5000, 6000],
   [0, 0, 0, 0, 3500, 3500, 3500, 5000, 6000],
   [0, 3000, 4000, 4000, 5000, 5000, 5000, 6000, 6000],
   [0, 0, 0, 0, 0, 0, 0, 0, 4000],
   [0, 0, 0, 0, 0, 0, 0, 0, 4000],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0]]

def tables : IO Unit := do
  for (t, rows) in [((0 : UInt64), printed551), (1, printed552)] do
    for (row, l) in rows.zip (List.range 9) do
      for (m, f) in row.zip (List.range 9) do
        cellCase t l.toUInt64 f.toUInt64 (if m == 0 then 0 else 1, m, 0)
        -- one milli-NM below a present minimum falls short, the minimum itself meets
        if m != 0 then
          distanceCase t l.toUInt64 f.toUInt64 1 m m (0, m, 0)
          distanceCase t l.toUInt64 f.toUInt64 1 (m - 1) (m - 1) (1, m, 0)
          distanceCase t l.toUInt64 f.toUInt64 1 (m - 1) m (2, m, 0)
        else
          distanceCase t l.toUInt64 f.toUInt64 1 0 0 (5, 0, 0)

/-! ## Distances -/

def distances : IO Unit := do
  -- 3.5 NM behind C for E: the boundary on each side
  distanceCase 0 2 4 1 3500 3500 (0, 3500, 0)
  distanceCase 0 2 4 1 3499 3500 (2, 3500, 0)
  distanceCase 0 2 4 1 3000 3499 (1, 3500, 0)
  distanceCase 0 2 4 1 3501 3500 (4, 3500, 0)
  distanceCase 0 2 4 1 0 top (2, 3500, 0)
  distanceCase 0 2 4 1 top top (0, 3500, 0)
  -- a distance that is not current, unknown, or in conflict
  distanceCase 0 2 4 2 9000 9000 (3, 3500, 0)
  distanceCase 0 2 4 0 9000 9000 (3, 3500, 0)
  distanceCase 0 2 4 3 9000 9000 (4, 3500, 0)
  -- counterfactual: the same distance against the two tables behind B for I
  distanceCase 0 1 8 1 5500 5500 (0, 5000, 0)
  distanceCase 1 1 8 1 5500 5500 (1, 6000, 0)
  -- an empty cell is no requirement, whatever the evidence
  distanceCase 0 5 8 1 100 200 (5, 0, 0)
  distanceCase 0 5 8 0 0 0 (5, 0, 0)
  distanceCase 1 5 8 1 100 200 (1, 4000, 0)
  -- malformed words, the first in argument order decides
  distanceCase 2 0 1 1 0 0 (3, 0, 1)
  distanceCase top 9 9 9 0 0 (3, 0, 1)
  distanceCase 0 1 top 7 0 0 (3, 0, 2)
  distanceCase 0 1 2 4 0 0 (3, 0, 3)
  for w in [2, high, top] do
    distanceCase w 0 1 1 0 0 (3, 0, 1)
    cellCase w 0 1 (0, 0, 1)
  for w in [9, high, top] do
    distanceCase 0 0 w 1 0 0 (3, 0, 2)
    cellCase 0 w 1 (0, 0, 2)
    cellCase 1 1 w (0, 0, 2)
  for w in badFacts do
    distanceCase 0 0 1 w 0 0 (3, 0, 3)
  for w in [9, high, top] do
    distanceCase 0 w 1 1 0 0 (3, 0, 2)
    cellCase 2 w 1 (0, 0, 1)
  cellCase 2 0 0 (0, 0, 1)
  cellCase 0 9 0 (0, 0, 2)
  cellCase 1 0 top (0, 0, 2)

def nowgts : IO Unit := do
  nowgtCase 1 2 1 10000 12000 (0, 0)
  nowgtCase 2 1 1 9999 10000 (2, 0)
  nowgtCase 2 1 1 5000 9999 (1, 0)
  nowgtCase 2 2 1 100 200 (5, 0)
  nowgtCase 0 2 1 100 200 (3, 0)
  nowgtCase 3 2 1 100 200 (4, 0)
  nowgtCase 1 0 2 20000 30000 (3, 0)
  nowgtCase 1 3 1 20000 30000 (0, 0)
  nowgtCase 1 1 1 10001 10000 (4, 0)
  nowgtCase 4 1 1 0 0 (3, 3)
  for w in badFacts do
    nowgtCase 1 w 1 0 0 (3, 3)
    nowgtCase w 1 1 0 0 (3, 3)
    nowgtCase 1 1 w 0 0 (3, 3)

/-! ## The on-approach test, the substitution, the parallel procedure, the notification -/

def facts : List Fact := [.unknown, .yes, .no, .conflict]

def approaches : IO Unit := do
  approachCase 1 1 0 0 1 (0, 0)
  approachCase 1 1 0 0 2 (2, 0)
  approachCase 1 1 0 0 0 (3, 0)
  approachCase 1 2 1 2499 1 (0, 0)
  approachCase 1 2 1 2500 1 (1, 0)
  approachCase 2 1 2 0 1 (1, 0)
  approachCase 1 1 1 3000 1 (4, 0)
  approachCase 1 0 2 0 1 (3, 0)
  approachCase 1 1 0 0 3 (4, 0)
  approachCase 4 1 1 0 1 (3, 3)
  for w in badFacts do
    approachCase w 1 0 0 1 (3, 3)
    approachCase 1 w 0 0 1 (3, 3)
    approachCase 1 1 w 0 1 (3, 3)
    approachCase 1 1 0 0 w (3, 3)
  for b in facts do
    for s in facts do
      for p in facts do
        for o in facts do
          for g in [(0 : UInt64), 699, 2499, 2500, top] do
            approachCase (factWord b) (factWord s) (factWord p) g (factWord o)
              (applicabilityWord (assessApproach b s p g o), 0)

def substitutions : IO Unit := do
  substituteCase 0 0 1 1 1 1 1 (⟨0, 0, 0, 0, 0, 0⟩, 0)
  substituteCase 3 0 1 1 1 1 1 (⟨1, 1, 0, 0, 0, 0⟩, 0)
  substituteCase 8 0 1 1 1 1 1 (⟨1, 1, 0, 0, 0, 0⟩, 0)
  substituteCase 1 5 8 1 1 1 1 (⟨1, 0, 1, 0, 0, 0⟩, 0)
  substituteCase 2 4 8 1 1 2 1 (⟨1, 0, 0, 0, 0, 1⟩, 0)
  substituteCase 2 4 8 1 1 2 2 (⟨2, 0, 0, 0, 0, 2⟩, 0)
  substituteCase 0 0 1 1 0 1 1 (⟨3, 0, 0, 0, 3, 0⟩, 0)
  substituteCase 0 0 1 3 1 1 1 (⟨4, 0, 0, 4, 0, 0⟩, 0)
  substituteCase 11 0 1 1 1 1 1 (unknownFindings, 4)
  substituteCase 0 9 1 1 1 1 1 (unknownFindings, 2)
  for e in facts do
    for b in facts do
      substituteCase 0 0 1 1 1 (factWord e) (factWord b)
        (encodeFindings (assessSubstitution .f396 .A .B .yes .yes e b), 0)
  -- every clause: only 3-9-6(f), (g), and (h) may be substituted
  for (c, k) in (List.range 11).zip [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] do
    substituteCase c.toUInt64 0 1 1 1 1 1 (⟨k, k, 0, 0, 0, 0⟩, 0)
  for c in [11, high, top] do
    substituteCase c 0 1 1 1 1 1 (unknownFindings, 4)
  -- a malformed word at every position, and the first malformed position decides
  for w in [9, high, top] do
    substituteCase 0 0 w 1 1 1 1 (unknownFindings, 2)
    substituteCase 0 w 1 4 1 1 1 (unknownFindings, 2)
  for w in [11, high, top] do
    substituteCase w 9 1 4 1 1 1 (unknownFindings, 4)
  for w in badFacts do
    substituteCase 0 0 1 1 1 1 w (unknownFindings, 3)
    substituteCase 0 0 1 w 1 1 1 (unknownFindings, 3)
    substituteCase 0 0 1 1 w 1 1 (unknownFindings, 3)
    substituteCase 0 0 1 1 1 w 1 (unknownFindings, 3)

def parallels : IO Unit := do
  parallelCase 4 8 1 700 1 1 2 (0, 1, 0)
  parallelCase 4 8 1 2499 1 1 2 (0, 1, 0)
  parallelCase 4 8 1 699 1 1 2 (5, 0, 0)
  parallelCase 4 8 1 2500 1 1 2 (5, 2, 0)
  parallelCase 4 8 1 1000 2 1 2 (1, 1, 0)
  parallelCase 4 8 1 1000 1 1 1 (1, 1, 0)
  parallelCase 4 8 1 1000 1 0 2 (3, 1, 0)
  parallelCase 3 8 1 1000 1 1 2 (5, 1, 0)
  parallelCase 4 8 2 1000 1 1 2 (5, 1, 0)
  parallelCase 4 8 0 1000 1 1 2 (3, 1, 0)
  parallelCase 4 8 3 1000 1 1 2 (4, 1, 0)
  parallelCase 9 8 1 1000 1 1 2 (3, 1, 2)
  parallelCase 4 8 1 0 1 1 7 (3, 0, 3)
  for w in [9, high, top] do
    parallelCase 4 w 1 1000 1 1 2 (3, 1, 2)
    parallelCase w 8 w 1000 1 1 2 (3, 1, 2)
  for w in badFacts do
    parallelCase 4 8 w 1000 1 1 2 (3, 1, 3)
    parallelCase 4 8 1 1000 w 1 2 (3, 1, 3)
    parallelCase 4 8 1 1000 1 w 2 (3, 1, 3)
    parallelCase 4 8 1 1000 1 1 w (3, 1, 3)

def notices : IO Unit := do
  matchCase 7 2 0 7 2 (1, 0)
  matchCase 7 2 1 7 2 (0, 0)
  matchCase 7 2 0 8 2 (0, 0)
  matchCase 7 2 0 7 1 (0, 0)
  matchCase 7 2 2 7 2 (0, 0)
  matchCase 7 2 3 7 2 (0, 5)
  noticeCase 1 1 2 1 (0, 0)
  noticeCase 1 0 1 1 (2, 0)
  noticeCase 1 0 2 1 (1, 0)
  noticeCase 1 0 2 2 (3, 0)
  noticeCase 2 0 2 1 (5, 0)
  noticeCase 0 0 2 1 (3, 0)
  noticeCase 3 1 2 1 (4, 0)
  noticeCase 4 0 0 0 (3, 3)
  noticeCase 1 2 0 0 (3, 6)
  noticeCase 1 0 4 0 (3, 3)
  for w in badFacts do
    noticeCase 1 0 w 1 (3, 3)
    noticeCase 1 0 1 w (3, 3)
    noticeCase w 2 0 0 (3, 3)
    noticeCase 1 2 w 0 (3, 6)
  for w in [2, high, top] do
    noticeCase 1 w 1 1 (3, 6)
  for k in [3, high, top] do
    matchCase 7 2 k 7 2 (0, 5)
  for n in facts do
    for d in [false, true] do
      for o in facts do
        for c in facts do
          noticeCase (factWord n) (bit d) (factWord o) (factWord c)
            (gradeWord (assessNotice n d o c), 0)

def cases : IO Unit := do
  tables
  distances
  nowgts
  approaches
  substitutions
  parallels
  notices

end TestSupport.ATC.RadarWake
