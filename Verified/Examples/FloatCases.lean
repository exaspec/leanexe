module

public import Verified.Examples.Floats
public import Verified.Examples.Floats32

@[expose] public section

namespace Verified.Examples

def words : List UInt64 :=
  [0, 1, 2, 7, 8, 255, 4294967295, 4294967296, 9223372036854775807, 9223372036854775808,
    18446744073709551614, 18446744073709551615]

/-- The host's argument for an array. -/
def arrayArg (xs : Array UInt64) : String :=
  "array-u64:" ++ ",".intercalate (xs.toList.map toString)

/-- The host's output for an array result. -/
def arrayOut (xs : Array UInt64) : String :=
  "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Floats: both zeros, small and large magnitudes of each sign, the smallest subnormal, both
infinities, and NaN. -/
def floats : List Float :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, -3.25, 2.0, 1e300, -1e-300, Float.ofBits 1, 1.0 / 0.0,
    -1.0 / 0.0, 0.0 / 0.0]

/-- Floats for the functions of two or three floats: both zeros, both infinities, NaN, and
values of each sign. -/
def someFloats : List Float := [0.0, -0.0, 1.0, -1.5, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 1e300]

/-- Bands for the functions of a float and a band: ordinary, reversed, empty, unbounded, from
`-0` to `0`, and with a NaN bound. -/
def bands : List (Float × Float) :=
  [(0.0, 1.0), (-1.0, 2.0), (1.0, 0.0), (1.5, 1.5), (-1.0 / 0.0, 1.0 / 0.0), (-0.0, 0.0),
    (0.0 / 0.0, 1.0)]

def floatArg (x : Float) : String := s!"f64:{x.toBits}"

def floats32 : List Float32 :=
  ([0, 0x80000000, 1, 0x007fffff, 0x00800000, 0x3f000000, 0x3f800000, 0xbf800000,
    0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000] : List UInt32).map Float32.ofBits

def float32Arg (x : Float32) : String := s!"f32:{x.toBits}"

def float32Words (xs : Array Float32) : Array UInt64 := xs.map fun x => x.toBits.toUInt64

def float32Arrays : List (Array Float32) :=
  [#[], #[Float32.ofBits 1], floats32.toArray,
    (List.range 64).toArray.map fun i => Float32.ofBits (UInt32.ofNat (0x3f000000 + i))]

/-- Words for `Float.ofBits`: NaN patterns with either sign and a signaling one, both
infinities, both zeros, the smallest subnormal, and words. -/
def floatWords : List UInt64 :=
  [0x7FF0000000000001, 0x7FF8000000000001, 0xFFF8000000000000, 0xFFFFFFFFFFFFFFFF,
    0x7FF0000000000000, 0xFFF0000000000000, 0x8000000000000000, 0x3FF0000000000000] ++ words

def shortCounts : List UInt64 := [0, 1, 2, 3, 7, 8, 64, 65, 1000]

/-- Shared by the full case executable and the two focused Wasmtime checks. -/
def floatCases : IO Unit := do
  for tag in ([0, 1, 2, 3, 4, 5, 6, 18446744073709551615] : List UInt64) do
    IO.println s!"floats32|literal|f32|i64:{tag}|{(Floats32.literal tag).toBits}|0|0"
  for w in ([0, 1, 16777215, 16777216, 16777217, 16777219, 0x7fffffff, 0x80000000,
      0xffffffff, 0x100000001, 0x7f800001, 0xffc00001, 0xffffffffffffffff] : List UInt64) do
    IO.println s!"floats32|convert|f32|i64:{w}|{(Floats32.convert w).toBits}|0|0"
    IO.println s!"floats32|ofBits|f32|i64:{w}|{(Floats32.ofBits w).toBits}|0|0"
    IO.println s!"floats32|signedConvert|f32|i64:{w}|{(Floats32.signedConvert w).toBits}|0|0"
    IO.println s!"floats32|roundTrip|i64|i64:{w}|{Floats32.roundTrip w}|0|0"
  for x in floats32 ++ [-2.5, -1.5, -0.5, 0.5, 1.5, 2.5, 3.5,
      2147483520, 2147483648, -2147483648, -2147483904, 18446744073709551616] do
    let a := float32Arg x
    IO.println s!"floats32|nearest|f32|{a}|{(Floats32.nearest x).toBits}|0|0"
    IO.println s!"floats32|truncate|i64|{a}|{Floats32.truncate x}|0|0"
    IO.println s!"floats32|signedTruncate|i64|{a}|{Floats32.signedTruncate x}|0|0"
  for n in ([0, 1, 7, 999] : List UInt64) do
    IO.println s!"floats32|guarded|f32|i64:{n} f32:1065353216|\
      {(Floats32.guarded n 1).toBits}|0|0"
    let (a, b, c) := Floats32.deep n 1.25 (-2.5)
    IO.println s!"floats32|deep|list:f32,f64,i64|i64:{n} f32:1067450368 f64:13836183955189006336|\
      {a.toBits} {b.toBits} {c}|0|0"
  IO.println "floats32|guarded|f32|i64:1000 f32:1065353216|trap"
  IO.println "floats32|deep|list:f32,f64,i64|i64:1000 f32:1067450368 f64:13836183955189006336|trap"
  for x in floats32 do
    let a := float32Arg x
    IO.println s!"floats32|identity|f32|{a}|{(Floats32.identity x).toBits}|0|0"
    IO.println s!"floats32|negate|f32|{a}|{(Floats32.negate x).toBits}|0|0"
    IO.println s!"floats32|absolute|f32|{a}|{(Floats32.absolute x).toBits}|0|0"
    IO.println s!"floats32|bits|i64|{a}|{Floats32.bits x}|0|0"
    for y in floats32 do
      let args := s!"{a} {float32Arg y}"
      IO.println s!"floats32|least|f32|{args}|{(Floats32.least x y).toBits}|0|0"
      IO.println s!"floats32|most|f32|{args}|{(Floats32.most x y).toBits}|0|0"
      for z in [(0 : Float32), 1.5] do
        let triple := s!"{args} {float32Arg z}"
        IO.println s!"floats32|arithmetic|f32|{triple}|{(Floats32.arithmetic x y z).toBits}|0|0"
        IO.println s!"floats32|hypot|f32|{triple}|{(Floats32.hypot x y z).toBits}|0|0"
        IO.println s!"floats32|piecewise|f32|{triple}|{(Floats32.piecewise x y z).toBits}|0|0"
        IO.println s!"floats32|inBand|i64|{triple}|{bit (Floats32.inBand x y z)}|0|0"
        IO.println s!"floats32|clamp|f32|{triple}|{(Floats32.clamp x y z).toBits}|0|0"
    for y in [(0.0 : Float), -3.25] do
      let (f, value, word) := Floats32.mixed x y 18446744073709551615
      IO.println s!"floats32|mixed|list:f64,f32,i64|{a} {floatArg y} \
        i64:18446744073709551615|{f.toBits} {value.toBits} {word}|0|0"
    for n in ([0, 1, 2, 7, 1024, 4096] : List UInt64) do
      IO.println s!"floats32|count|f32|i64:{n} {a}|{(Floats32.count n x).toBits}|0|0"
      IO.println s!"floats32|tailSign|f32|i64:{n} {a}|{(Floats32.tailSign n x).toBits}|0|0"
      IO.println s!"floats32|indexSum|f32|i64:{n} {a}|{(Floats32.indexSum n x).toBits}|0|0"
    for n in ([0, 1, 7, 64] : List UInt64) do
      IO.println s!"floats32|build|array-u64|i64:{n} {a}|\
        {arrayOut (float32Words (Floats32.build n x))}|1|1"
    let pairs : Array Floats32.PairValue := #[⟨x, -2.5⟩, ⟨x, 1.0⟩]
    let pairWords := (pairs.toList.flatMap fun p => [p.lo.toBits.toUInt64, p.hi.toBits]).toArray
    for i in ([0, 1, 2, 18446744073709551615] : List UInt64) do
      let pair := Floats32.paired pairs i
      IO.println s!"floats32|paired|list:f32,f64|{arrayArg pairWords} i64:{i}|\
        {pair.lo.toBits} {pair.hi.toBits}|1|1"
  for xs in float32Arrays do
    let a := arrayArg (float32Words xs)
    IO.println s!"floats32|same|array-u64|{a}|{arrayOut (float32Words (Floats32.same xs))}|1|1"
    let (first, second) := Floats32.duplicate xs
    IO.println s!"floats32|duplicate|list:array-u64,array-u64|{a}|\
      {arrayOut (float32Words first)} {arrayOut (float32Words second)}|2|2"
    IO.println s!"floats32|collect|array-u64|{a}|\
      {arrayOut (float32Words (Floats32.collect xs))}|2"
    for seed in [(0 : Float32), -1.25] do
      IO.println s!"floats32|total|f32|{a} {float32Arg seed}|\
        {(Floats32.total xs seed).toBits}|1|1"
      let result := Floats32.affine xs seed 0.5
      IO.println s!"floats32|affine|array-u64|{a} {float32Arg seed} f32:1056964608|\
        {arrayOut (float32Words result)}|2|2"
    for i in [0, 1, xs.size.toUInt64, 18446744073709551615] do
      IO.println s!"floats32|read|f32|{a} i64:{i}|{(Floats32.read xs i).toBits}|1|1"
    for x in floats32 do
      let args := s!"{a} {float32Arg x}"
      IO.println s!"floats32|push|array-u64|{args}|\
        {arrayOut (float32Words (Floats32.push xs x))}|1|2"
      let (values, size) := Floats32.borrowedPush xs x
      IO.println s!"floats32|borrowedPush|list:array-u64,i64|{args}|\
        {arrayOut (float32Words values)} {size}|2|2"
    for i in [0, 1, xs.size.toUInt64, xs.size.toUInt64 + 1, 18446744073709551615] do
      for x in [Float32.ofBits 0, Float32.ofBits 0x7fc00000] do
        IO.println s!"floats32|replace|array-u64|{a} i64:{i} {float32Arg x}|\
          {arrayOut (float32Words (Floats32.replace xs i x))}|1|1"
  for x in floats do
    let a := floatArg x
    IO.println s!"floats|negate|f64|{a}|{(Floats.negate x).toBits}"
    for (lo, hi) in bands do
      let band := s!"{a} {floatArg lo} {floatArg hi}"
      IO.println s!"floats|piecewise|f64|{band}|{(Floats.piecewise x lo hi).toBits}"
      IO.println s!"floats|inBand|i64|{band}|{bit (Floats.inBand x lo hi)}"
      IO.println s!"floats|clamp|f64|{band}|{(Floats.clamp x lo hi).toBits}"
      IO.println s!"floats|hypot|f64|{band}|{(Floats.hypot x lo hi).toBits}"
  for a in someFloats do
    for b in someFloats do
      let ab := s!"{floatArg a} {floatArg b}"
      IO.println s!"floats|least|f64|{ab}|{(Floats.least a b).toBits}"
      IO.println s!"floats|most|f64|{ab}|{(Floats.most a b).toBits}"
      IO.println s!"floats|combined|f64|{ab}|{(Floats.combined a b).toBits}"
      for c in [0.0, -0.0, 0.0 / 0.0, 2.5] do
        IO.println s!"floats|minSum|f64|{ab} {floatArg c}|{(Floats.minSum a b c).toBits}"
  for n in shortCounts do
    IO.println s!"floats|harmonic|f64|i64:{n}|{(Floats.harmonic n).toBits}"
    IO.println s!"floats|mean|f64|i64:{n}|{(Floats.mean n).toBits}"
  for x in floats ++ [0.0005, 0.9994, 1.8446744073709552e16, 1.8446744073709552e19, -0.5] do
    let a := floatArg x
    IO.println s!"floats|truncate|i64|{a}|{Floats.truncate x}"
    IO.println s!"floats|bits|i64|{a}|{Floats.bits x}"
    let (l1, l2) := Floats.literals x
    IO.println s!"floats|literals|list:f64,f64|{a}|{l1.toBits} {l2.toBits}"
    for k in [0, 1, 52, 1023] do
      IO.println s!"floats|scaleByPower|f64|{a} i64:{k}|{(Floats.scaleByPower x k).toBits}"
  for w in floatWords do
    IO.println s!"floats|ofBits|f64|i64:{w}|{(Floats.ofBits w).toBits}"
    IO.println s!"floats|roundTrip|i64|i64:{w}|{Floats.roundTrip w}"
  for x in someFloats do
    for xs in [#[], #[1, 2, 3]] do
      for (y, k) in [(2.0, 5), (0.0 / 0.0, 18446744073709551615), (-0.0, 0)] do
        for n in [0, 18446744073709551615] do
          let (r, m) := Floats.mixed n x xs (y, k)
          let args := s!"i64:{n} {floatArg x} {arrayArg xs} {floatArg y} i64:{k}"
          IO.println s!"floats|mixed|list:f64,i64|{args}|{r.toBits} {m}"

end Verified.Examples
