module

public import DirectX86.StackRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}

def registers (f : Frame) {n : Nat} (t : Runtime.Tree n) : Build Unit := do
  loadArgs n
  raw (bodyBytes t)
  saveA f.locals.length

open Stays in
theorem Stays.registers_t (f : Frame) (t : Runtime.Tree n) :
    Stays body (registers f t) := by
  unfold registers loadArgs
  range_steps

def planned (f : Frame) (fn : Function) (t : Runtime.Tree fn.numParams) : Build Unit := do
  let _ ← slot (fn.params ++ fn.locals).length
  registers f t

theorem Stays.planned_t (f : Frame) (fn : Function) (t : Runtime.Tree fn.numParams) :
    Stays body (planned f fn t) :=
  bind (slot_t _) fun _ => registers_t _ _

structure RegisterCode (v : View) (fn : Function) (t : Runtime.Tree fn.numParams)
    (start stop : Nat) (first last : Builder) : Prop extends
      Edges v {fn with locals := []} start stop first last where
  body : Seen v (planned v.frame fn t) first () last

theorem Definition.register (h : Definition m im z i fn a b)
    (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    {t : Runtime.Tree fn.numParams} (sel : selected m (m.imports.length+i) fn.numParams = some t) :
    ∃ f slots first last, RegisterCode ⟨f,im,z,slots⟩ fn t a.code.size b.code.size first last := by
  obtain ⟨_, f, first, _, _, label, front, _, rest⟩ := register_body h.run sel
  obtain ⟨bytes, mid, alloc, rest⟩ := build_bind rest
  obtain ⟨_, _, valid, done⟩ := build_bind rest
  obtain ⟨rfl, _⟩ := end_info valid
  have eq : registerBody f t = (registers f t >>= fun _ => leave f (peak t)) := by
    simp only [registerBody, registers, bind_assoc]
  rw [eq] at done
  obtain ⟨_, last, emit, done⟩ := build_bind done
  have code : (planned f fn t).run first = .ok ((),last) := by
    unfold planned
    rw [StateT.run_bind, alloc]
    exact emit
  obtain ⟨slots, outer, inner⟩ := h.edges built found label front code (Stays.planned_t _ _ _) done
  exact ⟨f, slots, first, last, outer, inner⟩

#print axioms Definition.register

end LeanExe.X86.Native.Interval
