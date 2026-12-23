import DirectX86.RuntimeExamples
import DirectX86.File
import DirectX86.ObjectFile
import DirectX86.Module
import LeanExe.Pipeline.FileBytes

/-! Check the named functions in the full module executables. These
modules have no imports or data segments. Their selected functions use
one to three i64 parameters and have a single i64 result. -/

namespace LeanExe.X86.Modules
open LeanExe.X86.Runtime LeanExe.X86.Link _root_.X86.Demo

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

structure Region where
  start : Nat
  size : Nat

def Region.bytes (r : Region) (e : Disk) :=
  fileBytes (e.read r.start r.size) r.size

/-- Version 2 of the instance descriptor. Function records have a
24-byte header and one padded vector of scalar type tags. Export records
have a 40-byte header followed by a padded length-delimited name. -/
def findFunction (o e : Disk) (name : String) (index arity : Nat) : Option Region := do
  let code ← locate o e .code
  let d ← locate o e .info
  let limit := d + o.length 2
  guard (d + 64 ≤ limit && e.read d 8 == 2 && e.read (d+32) 16 == 0)
  let count := e.read (d+48) 8
  guard (index < count)
  let mut p := d + 64 + 8 * e.read (d+24) 8
  let mut entries := #[]
  for _ in [:count] do
    guard (p+24 ≤ limit)
    let n := e.read (p+8) 8 + e.read (p+16) 8
    entries := entries.push p
    p := p + 24 + 8 * ((n+7)/8)
  let some f := entries[index]? | none
  let start := e.read f 8
  let stop := match entries[index+1]? with
    | some next => e.read next 8
    | none => o.length 1
  guard (start < stop && stop ≤ o.length 1)
  guard (e.read (f+8) 8 == arity && e.read (f+16) 8 == 1)
  guard (e.read (f+24) (arity+1) == FileNat.natOfBytes (List.replicate (arity+1) 0x7e))
  for _ in [:e.read (d+56) 8] do
    guard (p+40 ≤ limit)
    let n := e.read (p+32) 8
    guard (p+40+n ≤ limit)
    if n == name.toUTF8.size && e.read (p+40) n == FileNat.natOfBytes name.toUTF8.data.toList then
      guard (e.read p 8 == index && e.read (p+8) 8 == 0)
      return ⟨code + start, stop - start⟩
    p := p + 40 + 8 * ((n+7)/8)
  none

/-- Recompile just this function, including the frame, parameter loads,
body, result copy, exit paths and RET. The code is position independent.
Failure to resolve any external label here rejects the witness. -/
def isolated (m : Wasm.Module) (index : Nat) : Option (List _root_.X86.Byte) := do
  let f ← m.funcs[index]?
  let (_, b) ← ((Native.compileFunction m index f 4096).run
      { labels := Array.replicate m.funcs.length none }).toOption
  let bytes ← (Native.link b).toOption
  return bytes.data.toList.map UInt8.toBitVec

/-- Locate the body from the prologue size and register loads. No search
for the instruction sequence within the text or within a function. -/
def window (m : Wasm.Module) (index : Nat) (r : Region) (size : Nat) : Option Region := do
  let f ← m.funcs[index]?
  let skip ← Native.bodyOffset f
  guard (skip + size ≤ r.size)
  return ⟨r.start + skip, size⟩

def Located (o e : Disk) (m : Wasm.Module) (name : String) (index : Nat)
    {arity : Nat} (t : Tree arity) : Prop :=
  ∃ r body, findFunction o e name index arity = some r ∧
    isolated m index = some (r.bytes e) ∧
    window m index r (assemble t.code).length = some body ∧
    assemble t.code = body.bytes e

def verify (o e : Disk) (m : Wasm.Module) (name : String) (index arity : Nat) : Bool :=
  match findFunction o e name index arity, Native.selected m index arity with
  | some r, some t =>
    match window m index r (assemble t.code).length with
    | some body =>
      fileOk (isolated m index) (e.read r.start r.size) r.size &&
      fileOk (some (assemble t.code)) (e.read body.start body.size) body.size
    | none => false
  | _, _ => false

theorem located {o e : Disk} {m : Wasm.Module} {name : String} {index arity : Nat}
    {t : Tree arity} (selected : Native.selected m index arity = some t)
    (ok : verify o e m name index arity = true) : Located o e m name index t := by
  unfold verify at ok
  rw [selected] at ok
  cases hr : findFunction o e name index arity with
  | none => rw [hr] at ok; contradiction
  | some r =>
    rw [hr] at ok
    cases hw : window m index r (assemble t.code).length with
    | none => simp [hw] at ok
    | some body =>
      simp only [hw, Bool.and_eq_true] at ok
      exact ⟨r, body, hr, of_fileOk ok.1, hw, Option.some.inj (of_fileOk ok.2)⟩

#print axioms located

namespace Poly
open Verified.Examples.Poly

file_theorems source compiled "../../build/x86/general/poly.wasm" from compiled.bytes

def obj : Disk :=
  ⟨file_nat% "build/x86/general/poly.o", file_size% "build/x86/general/poly.o"⟩
def exe : Disk :=
  ⟨file_nat% "build/x86/general/poly", file_size% "build/x86/general/poly"⟩

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/general/poly.wasm")
    compiled.module obj exe :=
  artifacts source_file_decode linked (by decide +kernel)

#print axioms files

theorem poly_computes :
    Wasm.Encoding.decode (binary_file% "../../build/x86/general/poly.wasm") = .ok compiled.module ∧
    compiled.module.findExport "poly" = some 2 ∧
    ∃ t : Tree 3, Native.selected compiled.module 2 3 = some t ∧
      Located obj exe compiled.module "poly" 2 t ∧
      ∀ a b c, Computes t.code (LeanExe.X86.Poly.inputs a b c) (poly a b c) := by
  obtain ⟨t, _, selected, _⟩ := LeanExe.X86.Poly.runtime
  refine ⟨source_file_decode, LeanExe.X86.Poly.exported, t, selected,
    located selected (by decide +kernel), ?_⟩
  unfold Native.selected at selected
  split at selected <;> try contradiction
  intro a b c
  exact computes_of_pure selected fun env st => compiled.poly.pure env st (a, b, c)

#print axioms poly_computes

end Poly

namespace Calls
open Verified.Examples.Calls

file_theorems source compiled "../../build/x86/general/calls.wasm" from compiled.bytes

def obj : Disk :=
  ⟨file_nat% "build/x86/general/calls.o", file_size% "build/x86/general/calls.o"⟩
def exe : Disk :=
  ⟨file_nat% "build/x86/general/calls", file_size% "build/x86/general/calls"⟩

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/general/calls.wasm")
    compiled.module obj exe :=
  artifacts source_file_decode linked (by decide +kernel)

#print axioms files

theorem sq_computes :
    Wasm.Encoding.decode (binary_file% "../../build/x86/general/calls.wasm") = .ok compiled.module ∧
    compiled.module.findExport "sq" = some 2 ∧
    ∃ t : Tree 1, Native.selected compiled.module 2 1 = some t ∧
      Located obj exe compiled.module "sq" 2 t ∧
      ∀ x, Computes t.code (fun _ : Fin 1 => x) (sq x) := by
  obtain ⟨t, _, selected, _⟩ := LeanExe.X86.Square.runtime
  refine ⟨source_file_decode, LeanExe.X86.Square.exported, t, selected,
    located selected (by decide +kernel), ?_⟩
  unfold Native.selected at selected
  split at selected <;> try contradiction
  intro x
  exact computes_of_pure selected fun env st => compiled.sq.pure env st x

#print axioms sq_computes

theorem sumSq_computes :
    Wasm.Encoding.decode (binary_file% "../../build/x86/general/calls.wasm") = .ok compiled.module ∧
    compiled.module.findExport "sumSq" = some 3 ∧
    ∃ t : Tree 2, Native.selected compiled.module 3 2 = some t ∧
      Located obj exe compiled.module "sumSq" 3 t ∧
      ∀ x y, Computes t.code (SumSq.inputs x y) (sumSq x y) := by
  obtain ⟨t, _, selected, _⟩ := LeanExe.X86.SumSq.runtime
  refine ⟨source_file_decode, LeanExe.X86.SumSq.exported, t, selected,
    located selected (by decide +kernel), ?_⟩
  unfold Native.selected at selected
  split at selected <;> try contradiction
  intro x y
  exact computes_of_pure selected fun env st => compiled.sumSq.pure env st (x, y)

#print axioms sumSq_computes

end Calls

namespace Select
open Verified.Examples.Select

file_theorems source compiled "../../build/x86/general/select.wasm" from compiled.bytes

def obj : Disk :=
  ⟨file_nat% "build/x86/general/select.o", file_size% "build/x86/general/select.o"⟩
def exe : Disk :=
  ⟨file_nat% "build/x86/general/select", file_size% "build/x86/general/select"⟩

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/general/select.wasm")
    compiled.module obj exe :=
  artifacts source_file_decode linked (by decide +kernel)

#print axioms files

theorem clamp_computes :
    Wasm.Encoding.decode (binary_file% "../../build/x86/general/select.wasm") = .ok compiled.module ∧
    compiled.module.findExport "clamp" = some 4 ∧
    ∃ t : Tree 3, Native.selected compiled.module 4 3 = some t ∧
      Located obj exe compiled.module "clamp" 4 t ∧
      ∀ x lo hi, Computes t.code (Clamp.inputs x lo hi) (clamp x lo hi) := by
  obtain ⟨t, _, selected, _⟩ := LeanExe.X86.Clamp.runtime
  refine ⟨source_file_decode, LeanExe.X86.Clamp.exported, t, selected,
    located selected (by decide +kernel), ?_⟩
  unfold Native.selected at selected
  split at selected <;> try contradiction
  intro x lo hi
  exact computes_of_pure selected fun env st => compiled.clamp.pure env st (x, lo, hi)

#print axioms clamp_computes

end Select

end LeanExe.X86.Modules
