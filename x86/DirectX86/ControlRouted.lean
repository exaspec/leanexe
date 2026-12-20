module

public import DirectX86.ControlOutcome

/-! Recover conditional and loop bodies using the source program itself.
A successful plan contains a route through the whole native body.
Every potential target must be available before the route can run. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

structure Routed (m : Module) (im : Image) (i : Nat) (fn : Function) where
  entry : Nat
  here : im.entries[m.imports.length+i]? = some entry
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body (fn.numParams+fn.locals.length) = true
  params : fn.params = List.replicate fn.numParams .i64
  locals : fn.locals = List.replicate fn.locals.length .i64
  results : fn.results = [.i64]
  uniform : Flat.Uniform fn.body
  zeros : checkZero (Copy.window fn.numParams body (fn.numParams+fn.locals.length))
    fn.numParams fn.locals.length = true
  run : ∀ {e : Disk} {pos lim}, ReadyTargets m im e pos (sites fn) lim →
    Settles m (fn.numParams+fn.locals.length) 0 fn.body lim ∧
    Delivers m im e pos entry fn.numParams (fn.numParams+fn.locals.length) n body
      (localStart fn.numParams fn.locals.length) (15*fn.numParams+body.length)
      [] fn.body (sites fn) lim

def inspectRoute (m : Module) (im : Image) (i : Nat) (fn : Function) :
    Option (Routed m im i fn) := do
  let k := fn.numParams
  let r := k + fn.locals.length
  let idx := m.imports.length+i
  let ⟨entry, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let ⟨s, parsed⟩ ← (parse 64 fn.body).attach
  let path ← routeOutput m im entry k r n body s.output (localStart k fn.locals.length) 0
  if ok : checkFlow im.code im.entries idx k n body r ∧ fn.params = List.replicate k .i64 ∧
      fn.locals = List.replicate fn.locals.length .i64 ∧ fn.results = [.i64] ∧
      checkZero (Copy.window k body r) k fn.locals.length ∧ path.last = 15*k+body.length ∧ path.links [] then
    return ⟨entry, here, n, body, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1,
      (congrArg Flat.Uniform s.eq).mpr path.uniform, ok.2.2.2.2.1, by
      intro e pos lim deps
      have all : sites fn = s.segments := by rw [sites, parsed]
      rw [all] at deps ⊢
      obtain ⟨safe, steps⟩ := path.sound (labels := []) rfl ok.2.2.2.2.2.2 deps
      have pc : path.last = 15*k+body.length := ok.2.2.2.2.2.1
      have eq : fn.body = s.output.program := s.eq
      rw [← eq] at safe
      rw [pc, ← eq] at steps
      exact ⟨safe, steps⟩⟩
  else none

def rounds (m : Module) (im : Image) : Nat → List Bool
  | 0 => []
  | d+1 =>
    let prev := rounds m im d
    m.funcs.zipIdx.map fun (fn,i) =>
      im.verifyCall m i fn || (dependencies m prev (sites fn) && (inspectRoute m im i fn).isSome)

def routed (m : Module) (im : Image) (i : Nat) (fn : Function) : Option (Routed m im i fn) :=
  if dependencies m (rounds m im m.funcs.length) (sites fn) then inspectRoute m im i fn
  else none

#print axioms inspectRoute
#print axioms routed

end LeanExe.X86.Native.Control
