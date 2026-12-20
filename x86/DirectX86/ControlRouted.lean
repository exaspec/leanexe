module

public import DirectX86.ControlOutcome

/-! Recover conditional and loop bodies using the source program itself.
A successful plan contains a route through the whole native body.
Every potential target must be available before the route can run. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

def Split.segments {p : Program} (s : Split p) := s.main.segments ++ s.rest

def hasCalls (p : Program) := p.any fun i => match i with
  | .call _ => true
  | _ => false

def combined (fn : Function) : Bool :=
  match parse 64 fn.body with
  | none => false
  | some s => match s.main with
    | .plain _ => false
    | _ => hasCalls s.segments

def sites (fn : Function) : Program :=
  match parse 64 fn.body with
  | none => []
  | some s => s.segments

structure Routed (m : Module) (im : Image) (i : Nat) (fn : Function) where
  entry : Nat
  here : im.entries[m.imports.length+i]? = some entry
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body = true
  params : fn.params = List.replicate fn.numParams .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  run : ∀ {e : Disk} {pos}, compile m = .ok im →
    im.code.data.toList = e.bytes pos im.code.size →
    Motion m im e pos entry fn.numParams n body (15*fn.numParams) (15*fn.numParams+body.length)
      1 fn.body (sites fn)

def routed (m : Module) (im : Image) (i : Nat) (fn : Function) :
    Option (Routed m im i fn) := do
  let k := fn.numParams
  let idx := m.imports.length+i
  let ⟨entry, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let ⟨s, parsed⟩ ← (parse 64 fn.body).attach
  let head ← route m im entry k n body s.main (15*k)
  let tail ← stage m im entry k n body head.last 1 s.rest
  if ok : checkFlow im.code im.entries idx k n body ∧ fn.params = List.replicate k .i64 ∧
      fn.locals = [] ∧ fn.results = [.i64] ∧ tail.last = 15*k+body.length ∧
      dependencies m (graph m im m.funcs.length) s.segments then
    return ⟨entry, here, n, body, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, by
      intro e pos image same
      have deps := dependencies_ok (graph_ok image same _) ok.2.2.2.2.2
      have steps : Motion m im e pos entry k n body (15*k) (head.append tail).last 1
          (s.main.program ++ s.rest) s.segments := (head.append tail).sound deps
      have pc : (head.append tail).last = 15*k+body.length := ok.2.2.2.2.1
      have all : sites fn = s.segments := by rw [sites, parsed]
      rw [all]
      rw [pc, ← s.eq] at steps
      exact @steps⟩
  else none

#print axioms routed

end LeanExe.X86.Native.Control
