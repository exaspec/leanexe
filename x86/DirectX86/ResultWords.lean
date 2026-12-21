module

public import DirectX86.ArgumentArea
public import DirectX86.SourceTypes
public import DirectX86.TypedSpan

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Wasm Native.Typed

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

variable {first : Nat} {ts ps : List ValueType} {u₀ : Value} {ty : ValueType} {xs : List Value}

def ExactWords (ws : Words) (first : Nat) (vs : List Value) :=
  ∀ i x, vs[i]? = some x → ws (first+i) = bits x

def ExactVector (X : Setting) (v : MachineView) (s : Site) (vs : List Value) :=
  ∀ i x, vs[i]? = some x → word X v (s.vector.toNat+8*i) (bits x).toBitVec

theorem hasType.encodes (h : hasType u₀ ty) : Encodes ty (bits u₀) u₀ := by
  cases u₀ <;> cases ty <;> first | contradiction | constructor

theorem hasType.represents (h : hasType u₀ ty) : Represents (bits u₀).toBitVec u₀ := by
  generalize eq : bits u₀ = u
  have val := h.encodes
  rw [eq] at val
  cases val <;> simp [Represents]

theorem typed.atValue (ok : typed vs ts) (read : vs[i]? = some u₀) :
    ∃ ty, ts[i]? = some ty ∧ hasType u₀ ty := by
  have bound := (List.getElem?_eq_some_iff.mp read).1
  rw [typed.length ok] at bound
  obtain ⟨v,hit,good⟩ := ok.read (List.getElem?_eq_getElem bound)
  cases hit.symm.trans read
  exact ⟨_,List.getElem?_eq_getElem bound,good⟩

theorem ExactWords.represents (held : ExactWords ws first vs) (ok : typed vs ts) :
    AtWords ws first vs := by
  intro j val read
  rw [held _ _ read]
  exact (ok.atValue read).choose_spec.2.represents

theorem encodes_type {a : UInt64} (ok : Encodes ty a u₀) : hasType u₀ ty := by
  cases ok <;> trivial

theorem stack_values (fit : Fits ws first ts vs) :
    typed vs ts ∧ ExactWords ws first vs.reverse := by
  induction fit with
  | nil => exact ⟨trivial,fun _ _ hit => by simp at hit⟩
  | @cons t ts u vs head tail ih =>
    have ok := encodes_type head
    refine ⟨show hasType u t ∧ typed vs ts from ⟨ok,ih.1⟩,?_⟩
    intro i val read
    rw [List.reverse_cons] at read
    by_cases lt : i < vs.reverse.length
    · rw [List.getElem?_append_left lt] at read
      exact ih.2 _ _ read
    · have bound := (List.getElem?_eq_some_iff.mp read).1
      simp only [List.length_append,List.length_cons,List.length_nil] at bound
      have eq : i = vs.reverse.length := by omega
      subst i
      simp at read
      subst val
      rw [List.length_reverse,tail.length]
      exact head.word.symm

theorem ExactWords.stack (ok : typed vs ts) (held : ExactWords ws (first+ps.length) vs.reverse)
    (tail : Fits ws first ps xs) : Fits ws first (ts++ps) (vs++xs) := by
  induction vs generalizing ts with
  | nil => cases ts with
    | nil => exact tail
    | cons => contradiction
  | cons v vs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨good,rest⟩ := show hasType v t ∧ typed vs ts from ok
      rw [List.reverse_cons] at held
      refine .cons ?_ (ih rest ?_)
      · have top := held vs.reverse.length v (by simp)
        rw [List.length_reverse,typed.length rest] at top
        change Encodes t (ws (first + (ts++ps).length)) v
        rw [List.length_append,show first+(ts.length+ps.length) = first+ps.length+ts.length
          by omega,top]
        exact good.encodes
      · intro i x read
        exact held _ _ (by rwa [List.getElem?_append_left
          (List.getElem?_eq_some_iff.mp read).1])

theorem ExactVector.arguments (vals : ExactVector X v s vs) (place : Placed s m im)
    (ok : typed vs ts) (fit : vs.length ≤ s.count) : VectorAt X v s.vector vs := by
  have low : s.vector.toNat + 8*s.count < 2^47 :=
    place.low s.args (.tail _ (.tail _ List.mem_cons_self))
  exact ⟨by omega,fun i x found =>
    ⟨_,(ok.atValue found).choose_spec.2.represents,vals i x found _ (.inl rfl)⟩⟩

theorem ExactVector.refund (vals : ExactVector X v s vs) (place : Placed s m im)
    (fit : vs.length ≤ s.count) (step : Writes X s.debit.contains v w) : ExactVector X w s vs := by
  intro i x found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  refine step.word (vals i x found) ?_
  intro j hit money
  apply (place.args (by simp)).exclude _ (Site.in_context money)
  simp only [Site.args,Region.contains] at hit ⊢
  omega

theorem Window.exact_words {count : Nat} {F : Allocation m im X s h x size n stop}
    (win : Window size first count)
    (cells : Cells X s.code (Native.Interval.text im) F.layout.bp (size/8) ws v)
    (vals : ExactVector X v (F.child first count off) vs) (fit : vs.length ≤ count) :
    ExactWords ws first vs := by
  intro i x read
  have := (List.getElem?_eq_some_iff.mp read).1
  exact UInt64.toBitVec_inj.mp (word.unique (win.words cells i (by omega)) (vals _ _ read))

#print axioms stack_values
#print axioms ExactWords.stack
#print axioms ExactVector.refund

end LeanExe.X86.Execution
