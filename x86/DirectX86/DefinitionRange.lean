module

public import DirectX86.Exposure
public import DirectX86.Defined
public import DirectX86.EntryCharge
public import DirectX86.EntryTable

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {m : Module} {d : Nat} {f : Function}

theorem from_entry (h : (compileFunction m i f d).run a = .ok ((), b)) :
    b.labels[i]? = some (some a.code.size) := by
  cases sel : selected m i f.numParams with
  | none =>
    obtain ⟨_, _, _, _, _, _, label, front, seq, valid, done⟩ := stack_body h sel
    have lab := (Stays.enter_t _ front).marks (marked label)
    have mid := (Stays.sequence_t _ _ _ _ _ _ seq).marks lab
    exact (Stays.leave_t _ _ done).marks ((Stays.end_t (pol := body) _ _ valid).marks mid)
  | some t =>
    obtain ⟨_, _, _, _, _, label, front, _, done⟩ := register_body h sel
    obtain ⟨_, _, slot, done⟩ := build_bind done
    obtain ⟨_, _, valid, done⟩ := build_bind done
    have lab := (Stays.enter_t _ front).marks (marked label)
    have mid := (Stays.slot_t (pol := body) _ slot).marks lab
    exact (Stays.register_t _ _ done).marks ((Stays.end_t (pol := body) _ _ valid).marks mid)

theorem after_function (h : (later m d i).run b = .ok ((),z))
    (table : entryOffsets z (m.imports.length + m.funcs.length) = .ok im.entries)
    (linked : checkedLink z im.entries = .ok im.code) :
    Execution.stopOffset im (m.imports.length + i) = b.code.size := by
  obtain ⟨len, es⟩ := entryOffsets_ok table
  unfold later at h
  unfold Execution.stopOffset
  cases rest : m.funcs.drop (i+1) with
  | nil =>
    have bound := List.drop_eq_nil_iff.mp rest
    rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    rw [rest, functions] at h
    cases h
    exact linked_size linked
  | cons next tail =>
    have more := congrArg List.length rest
    rw [List.length_drop, List.length_cons] at more
    rw [rest, functions] at h
    obtain ⟨_, _, first, after⟩ := build_bind h
    have lab := (Stays.functions_t _ _ _ _ after).marks (from_entry first)
    rw [← Nat.add_assoc] at lab
    obtain ⟨pos, same, entry⟩ := es (m.imports.length+i+1) (by omega)
    rw [lab] at same
    cases same
    rw [entry]; rfl

structure Definition (m : Module) (im : Image) (z : Builder) (i : Nat)
    (fn : Function) (a b : Builder) : Prop where
  complete : Complete a
  entry : im.entries[m.imports.length+i]? = some a.code.size
  stop : Execution.stopOffset im (m.imports.length+i) = b.code.size
  run : (compileFunction m (m.imports.length+i) fn 4096).run a = .ok ((), b)
  suffix : Suffix whole b z im

theorem definition (h : Execution.Generated m im z) (fnd : m.funcs[i]? = some f) :
    ∃ a b, Definition m im z i f a b := by
  obtain ⟨a, b, pre, post, run, _⟩ := h.origin _ _ fnd
  obtain ⟨size, es⟩ := entryOffsets_ok h.table
  have lt := (List.getElem?_eq_some_iff.mp fnd).1
  obtain ⟨pos, same, atEntry⟩ := es (m.imports.length+i) (by omega)
  have after := Stays.later_t _ _ _ post
  rw [after.marks (from_entry run)] at same
  cases same
  exact ⟨a, b, (Stays.earlier_t _ _ _ pre).complete (by simp [Complete, initialBuilder]),
    atEntry, after_function post h.table h.link, run, (Suffix.last h.link).before after⟩

#print axioms definition

end LeanExe.X86.Native.Interval
