module

public import DirectX86.StackFunction
public import DirectX86.BudgetFile

/-! A per-function certificate over the exact output of compileObject.
Use the generated prologue length and the object's entry table to find
the expression in the linked executable. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.X86.Native

def stackOffset (fn : Wasm.Function) : Option Nat := do
  let (_, b) ← ((enter fn).run {}).toOption
  return b.code.size

def checkStack (obj exe : Disk) (idx : Nat) (fn : Wasm.Function) (k n : Nat) (t : Slot.Expr) : Bool :=
  match obj.entries, locate obj exe .code, stackOffset fn with
  | some entries, some code, some skip =>
    match entries[idx]? with
    | none => false
    | some start =>
      let stop := entries[idx+1]?.getD (obj.length 1)
      let body := t.bytes k
      t.accepts fn.params n k && 38 ≤ skip &&
        start + skip + body.length ≤ stop && stop ≤ obj.length 1 &&
        8*n ≤ exe.read (code+start+34) 4 &&
        exe.agrees (code+start+skip) body.length body.toByteArray
  | _, _, _ => false

def StackArtifact (src : ByteArray) (m : Wasm.Module) (obj exe : Disk)
    (i : Nat) (fn : Wasm.Function) (k n : Nat) (t : Slot.Expr) : Prop :=
  Artifacts src m obj exe ∧ Object.compileObject src = .ok obj.contents ∧
    Budget.Guarded m obj exe ∧ m.funcs[i]? = some fn ∧ Slot.Signature fn k t ∧
    let idx := m.imports.length + i
    selected m idx fn.numParams = none ∧
    ∃ entries code start skip, obj.entries = some entries ∧ locate obj exe .code = some code ∧
      entries[idx]? = some start ∧ stackOffset fn = some skip ∧
      let stop := entries[idx+1]?.getD (obj.length 1)
      let len := (t.bytes k).length
      38 ≤ skip ∧ start + skip + len ≤ stop ∧ stop ≤ obj.length 1 ∧
      8*n ≤ exe.read (code+start+34) 4 ∧ t.peak k ≤ n ∧
      t.bytes k = exe.bytes (code+start+skip) len ∧
      Slot.ImplementsFunction m idx n k t.steps (exe.bytes (code+start+skip) len) t

theorem Artifacts.stack_function {src : ByteArray} {m : Wasm.Module} {obj exe : Disk}
    (files : Artifacts src m obj exe) (compiled : Object.compileObject src = .ok obj.contents)
    (guarded : Budget.Guarded m obj exe)
    {i : Nat} {fn : Wasm.Function} {k n : Nat} {t : Slot.Expr}
    (atFn : m.funcs[i]? = some fn) (sig : Slot.Signature fn k t)
    (stack : selected m (m.imports.length + i) fn.numParams = none)
    (ok : checkStack obj exe (m.imports.length + i) fn k n t = true) :
    StackArtifact src m obj exe i fn k n t := by
  refine ⟨files, compiled, guarded, atFn, sig, stack, ?_⟩
  unfold checkStack at ok
  split at ok
  next entries code skip table atCode offset =>
    split at ok
    · contradiction
    next start entry =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨accept, header⟩, fit⟩, stop⟩, size⟩, same⟩ := ok
      have bytes := Disk.agrees_bytes same
      rw [List.toList_data_toByteArray] at bytes
      refine ⟨entries, code, start, skip, table, atCode, entry, offset, header, fit, stop,
        size, Slot.Expr.peak_le accept, bytes, ?_⟩
      rw [← bytes]
      exact Slot.Expr.function atFn sig accept
  next => contradiction

#print axioms Artifacts.stack_function

end LeanExe.X86.Link
