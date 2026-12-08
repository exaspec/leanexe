module

public import Verified.Reflect.Command

@[expose] public section

/-! A program of the verified compiler: parameter modes.  The reflector makes a parameter that
holds arrays owned when the body consumes it where it dies, and a caller then moves an owned
variable that dies at the call into the function instead of copying it.  A parameter that the
body reads, or uses again after the consuming use, stays borrowed.  A tuple parameter is owned
when the body consumes one of its arrays, as `swapPair` and `parseStep` do: the loop of `parse`
moves its state, a tuple of a word, a flag, and an array, into `parseStep` at each position, and
`parseStep` extends the array in place, so `parse` runs in time and allocates bytes linear in its
input.  The code keeps every variable of a call's arguments live until the call returns, so
`nestedFirst` of `nestedCompiled`, which passes an element of `bumpEach xs` to `plusOne`, takes
`xs` borrowed, and its call of `bumpEach` copies the array, while `namedFirst`, which names the
element by `let` first, takes `xs` owned and moves it into `bumpEach`.  `byHand` is a program
written without the reflector whose parameters are owned without such a use: one function never
reads its array parameter and releases it at entry, and the other reads it last with `size`, which
releases it. -/

namespace Verified.Examples.Modes

def same (xs : Array UInt64) : Array UInt64 := xs

def withCount (xs : Array UInt64) : UInt64 × Array UInt64 := (xs.size.toUInt64, xs)

def bump (xs : Array UInt64) (i : UInt64) : Array UInt64 := xs.set! i.toNat (xs[i.toNat]! + 1)

def bumpFirst (xs : Array UInt64) : Array UInt64 := bump xs 0

def bumpTwice (xs : Array UInt64) : Array UInt64 := bump (bump xs 0) 1

def bumpLast (xs : Array UInt64) : Array UInt64 := bump xs (xs.size.toUInt64 - 1)

def bumpAll (xs : Array UInt64) : Array UInt64 :=
  LeanExe.loop xs.size.toUInt64 xs fun i ys => bump ys i

def addSelf (xs : Array UInt64) : Array UInt64 := xs ++ xs

def sizes (p : Array UInt64 × Array UInt64) : UInt64 := p.1.size.toUInt64 + p.2.size.toUInt64

def pairArg (xs : Array UInt64) : UInt64 × Array UInt64 := (sizes (xs, xs), xs)

def swapPair (p : Array UInt64 × Array UInt64) : Array UInt64 × Array UInt64 := (p.2, p.1)

def both (xs ys : Array UInt64) : Array UInt64 × Array UInt64 := (xs, ys)

def twoSame (xs : Array UInt64) : Array UInt64 × Array UInt64 := both xs xs

def bumpKeep (xs : Array UInt64) : Array UInt64 × Array UInt64 := (bump xs 0, xs)

/-- The state of `parse` after position `i` of `m`: at a line's end, the next line's start, the
flag, which stays true while every line has at least three bytes, and the positions with the
line's start and end pushed.  The state is owned, so the pushes extend its array in place. -/
def parseStep (m : LeanExe.Bytes) (st : UInt64 × Bool × Array UInt64) (i : UInt64) :
    UInt64 × Bool × Array UInt64 :=
  if i == m.size || m.get i == 10 then
    if st.1 < i then (i + 1, st.2.1 && st.1 + 3 ≤ i, (st.2.2.push st.1).push i)
    else (i + 1, st.2.1, st.2.2)
  else st

/-- The positions of the lines of `m`, two to a line, or the empty array when a line is short.
The loop moves its state into `parseStep` at each position. -/
def parse (m : LeanExe.Bytes) : Array UInt64 :=
  let st := LeanExe.loop (m.size + 1) ((0 : UInt64), true, (#[] : Array UInt64))
    fun i st => parseStep m st i
  if st.2.1 then st.2.2 else #[]

verified_compile compiled := [same, withCount, bump, bumpFirst, bumpTwice, bumpLast, bumpAll,
  addSelf, sizes, pairArg, swapPair, both, twoSame, bumpKeep, parseStep, parse]

/-- The theorem for an owned array parameter takes the argument as `Moved (Array UInt64)`. -/
example : LeanExe.Pipeline.ImplementsA true compiled.module 2
    (fun (x : LeanExe.Pipeline.Moved (Array UInt64)) => same x.val) (fun _ _ _ => True)
    (fun _ _ _ _ _ => True) :=
  compiled.same.implements

/-- `xs` with each element incremented, in place. -/
def bumpEach (xs : Array UInt64) : Array UInt64 :=
  LeanExe.loop xs.size.toUInt64 xs fun i ys => ys.set! i.toNat (ys[i.toNat]! + 1)

def plusOne (x : UInt64) : UInt64 := x + 1

/-- The call of `bumpEach` inside the word argument of `plusOne`. -/
def nestedFirst (xs : Array UInt64) : UInt64 := plusOne (bumpEach xs)[(0 : UInt64).toNat]!

/-- `nestedFirst` with the argument of `plusOne` named by `let`. -/
def namedFirst (xs : Array UInt64) : UInt64 :=
  let x := (bumpEach xs)[(0 : UInt64).toNat]!
  plusOne x

verified_compile nestedCompiled := [bumpEach, plusOne, nestedFirst, namedFirst]

/-- `nestedFirst` takes `xs` borrowed, since the code keeps every variable of a call's arguments
live until the call returns, so its call of `bumpEach` copies the array. -/
theorem nestedFirst_modes : nestedCompiled.nestedFirst.func.modes = [.borrowed] := rfl

theorem nestedFirst_bound (xs : Array UInt64) :
    nestedCompiled.nestedFirst.bound xs = Verified.blockCost xs.size :=
  nestedCompiled.nestedFirst.bound_eq xs

/-- `namedFirst` takes `xs` owned and moves it into `bumpEach`, which updates it in place. -/
theorem namedFirst_modes : nestedCompiled.namedFirst.func.modes = [.owned] := rfl

theorem namedFirst_bound (xs : Array UInt64) : nestedCompiled.namedFirst.bound ⟨xs⟩ = 0 :=
  nestedCompiled.namedFirst.bound_eq xs

theorem nestedFirst_eq_namedFirst : nestedFirst = namedFirst := rfl

/-- `dropArg xs n = n`, with `xs` owned and never read. -/
def dropArg (S : List Sig) : Func S where
  name := "dropArg"
  params := [.array .word, .word]
  result := .word
  body := .var (.there .here)
  placeArgs := rfl
  modes := [.owned]

/-- `sizeOwned xs = xs.size`, with `xs` owned. -/
def sizeOwned (S : List Sig) : Func S where
  name := "sizeOwned"
  params := [.array .word]
  result := .word
  body := .size .here
  placeArgs := rfl
  modes := [.owned]

def byHand := Prog.consSig (sizeOwned _) (Prog.consSig (dropArg []) .nil)

def byHandModule : Wasm.Module := compile byHand

end Verified.Examples.Modes
