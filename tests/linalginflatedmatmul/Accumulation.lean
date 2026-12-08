import Library.Numerics.LinearAlgebra.Inflated.MidRad.Program
import Library.Numerics.LinearAlgebra.Inflated.MidRad.Encoding
import Verified.Reflect.Command

/-!
Measurement only, run by `make linalginflatedmatmul-accumulation`: the passes of the entries of
`intervalMatMul` and `midRadMul`, each as an export over all `m p` entries of a product,
in the programs' left-to-right order, unrolled four times in that order, and with four independent
accumulators over `t ≡ 0, 1, 2, 3 (mod 4)` combined at the end, for `k` a multiple of 4, and the
magnitude pass with every operation rounded to nearest in place of the checked outward steps.  The file
writes the module to `build/verified/accumulation.wasm`.  No theorem states what the variants
compute; `tests/linalginflatedmatmul/accumulation.py` times them.
-/

namespace Tests.Accumulation

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Inflated (selEnd magTerm)
open Library.Numerics.LinearAlgebra.Inflated.MatMul (selDotCol magBoundCol)
open Library.Numerics.LinearAlgebra.Inflated.MidRad (radTerm radCol)

structure Quad where
  st : UInt64
  a : Float
  b : Float
  c : Float
  d : Float
  deriving Inhabited

def bad : Quad := ⟨1, 0.0, 0.0, 0.0, 0.0⟩

instance : LeanExe.Pipeline.Flat Quad (UInt64 × Float × Float × Float × Float) :=
  ⟨fun q => (q.st, q.a, q.b, q.c, q.d)⟩

/-- Four outward accumulators of `magTerm`. -/
def magQuadCol (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  let q := LeanExe.loop (k / 4) (⟨0, 0.0, 0.0, 0.0, 0.0⟩ : Quad) fun b s =>
    let t := 4 * b
    let u0 := magTerm A[(aoff + t).toNat]! lo[(t * p + j).toNat]! hi[(t * p + j).toNat]!
    let u1 := magTerm A[(aoff + t + 1).toNat]! lo[((t + 1) * p + j).toNat]! hi[((t + 1) * p + j).toNat]!
    let u2 := magTerm A[(aoff + t + 2).toNat]! lo[((t + 2) * p + j).toNat]! hi[((t + 2) * p + j).toNat]!
    let u3 := magTerm A[(aoff + t + 3).toNat]! lo[((t + 3) * p + j).toNat]! hi[((t + 3) * p + j).toNat]!
    let r0 := outAdd true s.a u0.value
    let r1 := outAdd true s.b u1.value
    let r2 := outAdd true s.c u2.value
    let r3 := outAdd true s.d u3.value
    if s.st == 0 && u0.status == 0 && u1.status == 0 && u2.status == 0 && u3.status == 0 &&
        r0.status == 0 && r1.status == 0 && r2.status == 0 && r3.status == 0 then
      ⟨0, r0.value, r1.value, r2.value, r3.value⟩
    else bad
  (outAdd true (outAdd true q.a q.b).value (outAdd true q.c q.d).value).value

/-- Four accumulators of the sign-selected products, rounded to nearest. -/
def selQuadCol (up : Bool) (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  let q := LeanExe.loop (k / 4) (⟨0, 0.0, 0.0, 0.0, 0.0⟩ : Quad) fun b s =>
    let t := 4 * b
    let w0 := A[(aoff + t).toNat]!
    let w1 := A[(aoff + t + 1).toNat]!
    let w2 := A[(aoff + t + 2).toNat]!
    let w3 := A[(aoff + t + 3).toNat]!
    ⟨0, s.a + w0 * selEnd up w0 lo[(t * p + j).toNat]! hi[(t * p + j).toNat]!,
      s.b + w1 * selEnd up w1 lo[((t + 1) * p + j).toNat]! hi[((t + 1) * p + j).toNat]!,
      s.c + w2 * selEnd up w2 lo[((t + 2) * p + j).toNat]! hi[((t + 2) * p + j).toNat]!,
      s.d + w3 * selEnd up w3 lo[((t + 3) * p + j).toNat]! hi[((t + 3) * p + j).toNat]!⟩
  (q.a + q.b) + (q.c + q.d)

/-- Four outward accumulators of `radTerm`. -/
def radQuadCol (mA rA mB rB : Array Float) (aoff j p k : UInt64) : Float :=
  let q := LeanExe.loop (k / 4) (⟨0, 0.0, 0.0, 0.0, 0.0⟩ : Quad) fun b s =>
    let t := 4 * b
    let u0 := radTerm mA[(aoff + t).toNat]! rA[(aoff + t).toNat]! mB[(t * p + j).toNat]! rB[(t * p + j).toNat]!
    let u1 := radTerm mA[(aoff + t + 1).toNat]! rA[(aoff + t + 1).toNat]! mB[((t + 1) * p + j).toNat]! rB[((t + 1) * p + j).toNat]!
    let u2 := radTerm mA[(aoff + t + 2).toNat]! rA[(aoff + t + 2).toNat]! mB[((t + 2) * p + j).toNat]! rB[((t + 2) * p + j).toNat]!
    let u3 := radTerm mA[(aoff + t + 3).toNat]! rA[(aoff + t + 3).toNat]! mB[((t + 3) * p + j).toNat]! rB[((t + 3) * p + j).toNat]!
    let r0 := outAdd true s.a u0.value
    let r1 := outAdd true s.b u1.value
    let r2 := outAdd true s.c u2.value
    let r3 := outAdd true s.d u3.value
    if s.st == 0 && u0.status == 0 && u1.status == 0 && u2.status == 0 && u3.status == 0 &&
        r0.status == 0 && r1.status == 0 && r2.status == 0 && r3.status == 0 then
      ⟨0, r0.value, r1.value, r2.value, r3.value⟩
    else bad
  (outAdd true (outAdd true q.a q.b).value (outAdd true q.c q.d).value).value

/-- Four terms per iteration with one accumulator, in the left-to-right order of `selDotCol`. -/
def selUnrollCol (up : Bool) (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  LeanExe.loop (k / 4) 0.0 fun b acc =>
    let t := 4 * b
    let w0 := A[(aoff + t).toNat]!
    let w1 := A[(aoff + t + 1).toNat]!
    let w2 := A[(aoff + t + 2).toNat]!
    let w3 := A[(aoff + t + 3).toNat]!
    acc + w0 * selEnd up w0 lo[(t * p + j).toNat]! hi[(t * p + j).toNat]!
      + w1 * selEnd up w1 lo[((t + 1) * p + j).toNat]! hi[((t + 1) * p + j).toNat]!
      + w2 * selEnd up w2 lo[((t + 2) * p + j).toNat]! hi[((t + 2) * p + j).toNat]!
      + w3 * selEnd up w3 lo[((t + 3) * p + j).toNat]! hi[((t + 3) * p + j).toNat]!

/-- Four magnitude terms per iteration with one outward accumulator, left to right. -/
def magUnrollCol (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  let q := LeanExe.loop (k / 4) (⟨0, 0.0⟩ : Checked) fun b s =>
    let t := 4 * b
    let u0 := magTerm A[(aoff + t).toNat]! lo[(t * p + j).toNat]! hi[(t * p + j).toNat]!
    let u1 := magTerm A[(aoff + t + 1).toNat]! lo[((t + 1) * p + j).toNat]! hi[((t + 1) * p + j).toNat]!
    let u2 := magTerm A[(aoff + t + 2).toNat]! lo[((t + 2) * p + j).toNat]! hi[((t + 2) * p + j).toNat]!
    let u3 := magTerm A[(aoff + t + 3).toNat]! lo[((t + 3) * p + j).toNat]! hi[((t + 3) * p + j).toNat]!
    let r0 := outAdd true s.value u0.value
    let r1 := outAdd true r0.value u1.value
    let r2 := outAdd true r1.value u2.value
    let r3 := outAdd true r2.value u3.value
    if s.status == 0 && u0.status == 0 && u1.status == 0 && u2.status == 0 && u3.status == 0 &&
        r0.status == 0 && r1.status == 0 && r2.status == 0 && r3.status == 0 then r3
    else rejectedChecked
  q.value

/-- `Σₜ |A[aoff + t]| max(|lo[t p + j]|, |hi[t p + j]|)` with every operation rounded to nearest,
left to right: the magnitude without the checked outward steps. -/
def magNearCol (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  LeanExe.loop k 0.0 fun t acc =>
    acc + A[(aoff + t).toNat]!.abs * fmax lo[(t * p + j).toNat]!.abs hi[(t * p + j).toNat]!.abs

def magNear (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => magNearCol A lo hi (e / p * k) (e % p) p k

def sumUnroll (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => selUnrollCol false A lo hi (e / p * k) (e % p) p k

def magUnroll (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => magUnrollCol A lo hi (e / p * k) (e % p) p k

def magSeq (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => (magBoundCol A lo hi (e / p * k) (e % p) p k).value

def magQuad (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => magQuadCol A lo hi (e / p * k) (e % p) p k

def sumSeq (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => selDotCol false A lo hi (e / p * k) (e % p) p k

def sumQuad (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => selQuadCol false A lo hi (e / p * k) (e % p) p k

def radSeq (mA rA mB rB : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => (radCol mA rA mB rB (e / p * k) (e % p) p k).value

def radQuad (mA rA mB rB : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => radQuadCol mA rA mB rB (e / p * k) (e % p) p k

/-- The same output with one read of each array per entry and no loop: the baseline of process
start, module load, and the transfer of the arrays. -/
def touch (A lo hi : Array Float) (m k p : UInt64) : Array Float :=
  LeanExe.build (m * p) fun e => A[(e / p * k).toNat]! + lo[(e % p).toNat]! + hi[(e % p).toNat]!

open Library.Numerics.LinearAlgebra.Inflated
  Library.Numerics.LinearAlgebra.Inflated.MatMul Library.Numerics.LinearAlgebra.Inflated.MidRad in
verified_compile (exports := [magSeq, magQuad, sumSeq, sumQuad, radSeq, radQuad, touch, sumUnroll,
    magUnroll, magNear])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, fmax, selEnd,
    magTerm, selDotCol, magBoundCol, radTerm, radCol, magQuadCol, selQuadCol, radQuadCol,
    selUnrollCol, magUnrollCol, magNearCol, sumUnroll, magUnroll, magNear, magSeq,
    magQuad, sumSeq, sumQuad, radSeq, radQuad, touch]

#eval show IO Unit from do
  let bytes ← IO.ofExcept (Wasm.Encoding.encode compiled.module)
  IO.FS.writeBinFile "build/verified/accumulation.wasm" bytes
  IO.println s!"{bytes.size} bytes; exports {compiled.module.exports.map (·.name)}"

end Tests.Accumulation
