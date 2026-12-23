module

public import DirectX86.InstanceCells
public import DirectX86.StackReturn

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

def Site.first (s : Site) : Region := ⟨s.instancePtr.globals.toNat, 8⟩

def Site.outputs (s : Site) (i : Nat) := s.first.contains i ∨ s.args.contains i

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {v w u : MachineView} {i : Nat} {old new : UInt64}
    {args : List Wasm.Value} {a b : IntRegs} {status : U64} {Q : MachineView → Prop}

theorem Site.first_mem (pos : 0 < m.globals.length) (hit : s.first.contains i) :
    (s.globals m).contains i := by
  simp only [Region.contains, first, globals] at *
  omega

theorem Placed.outputs (h : Placed s m im) (pos : 0 < m.globals.length) :
    Allowed s m s.outputs := by
  constructor
  · rintro j (left | right)
    · exact ⟨s.globals m, by simp [Site.data, Site.globals, Instance.regions], Site.first_mem pos left⟩
    · exact ⟨s.args, by simp [Site.data], right⟩
  · rintro j inField (left | right)
    · exact (h.context (by simp)).exclude (Site.in_context inField) (Site.first_mem pos left)
    · exact (h.args (by simp)).exclude right (Site.in_context inField)
  · rintro j stack (left | right)
    · exact (h.stack (by simp)).exclude stack (Site.first_mem pos left)
    · exact (h.stack (by simp)).exclude stack right

theorem Writes.header (change : Writes X (s.changed s.outputs) v w)
    (h : Placed s m im) (pos : 0 < m.globals.length)
    {p y} (held : Execution.word X v p y)
    (within : s.instancePtr.base.toNat ≤ p ∧ p+8 ≤ s.instancePtr.base.toNat + 48)
    (other : p+8 ≤ s.debit.base ∨ s.debit.base+8 ≤ p) : Execution.word X w p y := by
  apply change.word held
  intro j hit
  have here : s.context.contains j := by simp only [Region.contains, Site.context] at *; omega
  rintro ((stack | debit) | first | arg)
  · exact (h.stack (by simp)).exclude stack here
  · simp only [Region.contains, Site.debit] at hit debit other
    omega
  · exact (h.context (by simp)).exclude here (Site.first_mem pos first)
  · exact (h.args (by simp)).exclude arg here

theorem Placed.keepsOther (h : Placed s m im) (hi : i < m.globals.length) (lo : 0 < i) :
    clear (s.changed s.outputs) ⟨s.instancePtr.globals.toNat+8*i, 8⟩ := by
  intro j hit
  have here : (s.globals m).contains j := by simp only [Region.contains, Site.globals] at *; omega
  rintro ((stack | debit) | first | arg)
  · exact (h.stack (by simp)).exclude stack here
  · exact (h.context (by simp)).exclude (Site.in_context debit) here
  · simp only [Region.contains, Site.first] at hit first
    omega
  · exact (h.args (by simp)).exclude arg here

theorem Placed.keepsHeap (h : Placed s m im) (pos : 0 < m.globals.length) :
    clear (s.changed s.outputs) (s.heap m) := by
  rintro j here ((stack | debit) | first | arg)
  · exact (h.stack (by simp)).exclude stack here
  · exact (h.context (by simp)).exclude (Site.in_context debit) here
  · exact h.heap.exclude (Site.first_mem pos first) here
  · exact (h.args (by simp)).exclude arg here

theorem Back.replaceFirst {rest : List Wasm.Value}
    (h : Placed s m im) (d : Data m X s.instancePtr st v s.budget)
    (head : st.globals.globals = .i64 old :: rest)
    (back : Back X s s.outputs status Q a v b w)
    (read : ∀ z, Q z → word X z s.instancePtr.globals.toNat new.toBitVec) :
    Data m X s.instancePtr {st with globals := ⟨.i64 new :: rest⟩} w s.budget := by
  have len := d.toShape.length
  rw [head, List.length_cons] at len
  have pos : 0 < m.globals.length := by omega
  have ty := d.types
  rw [head] at ty
  refine ⟨⟨d.distinct, ?_, d.limit, d.growth, d.unused⟩, ?_, ?_, ?_, ?_, back.budget, ?_, ?_, ?_⟩
  · change typed (.i64 new :: rest) _
    revert ty
    generalize m.globals.map _ = ts
    cases ts with
    | nil => exact False.elim
    | cons t ts =>
      cases t <;> simp [typed, hasType]
  · exact back.wrote.header h pos d.base (by omega) (by simp [Site.debit])
  · exact back.wrote.header h pos d.pages (by omega) (by simp only [Site.debit]; omega)
  · exact back.wrote.header h pos d.cap (by omega) (by simp only [Site.debit]; omega)
  · exact back.wrote.header h pos d.table (by omega) (by simp only [Site.debit]; omega)
  · exact back.wrote.header h pos d.callback (by omega) (by simp only [Site.debit]; omega)
  · intro j x get
    change (.i64 new :: rest)[j]? = some x at get
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst x
      obtain ⟨z, post, refund⟩ := back.post
      refine ⟨new.toBitVec, rfl, refund.word (read z post) ?_⟩
      intro k inside
      exact fun debit => (h.context (by simp)).exclude (Site.in_context debit)
        (Site.first_mem pos inside)
    | succ j =>
      have lt : j+1 < m.globals.length := by
        have := (List.getElem?_eq_some_iff.mp get).1
        rw [List.length_cons] at this
        omega
      obtain ⟨y, rep, oldWord⟩ := d.global (j+1) x (by rw [head]; exact get)
      exact ⟨y, rep, back.wrote.word oldWord (h.keepsOther lt (by omega))⟩
  · intro j lt k access
    apply back.wrote.keep (d.bytes j lt k access)
    intro p inside
    apply h.keepsHeap pos p
    simp only [Region.contains, Site.heap, List.length_cons, List.length_nil] at *
    omega

#print axioms Back.replaceFirst

end LeanExe.X86.Execution
