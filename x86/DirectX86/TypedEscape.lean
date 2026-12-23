module

public import DirectX86.TypedPartial

/-! Relate an outward jump to its source label and the saved operand suffix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control


structure Mark where
  saved : List ValueType
  carried : List ValueType

def Shallow (ls : List Mark) (floor : Nat) : Prop :=
  ∀ {j : Nat} {l : Mark}, ls[j]? = some l → l.saved.length ≤ floor

variable {α : Type} {st : Store α} {ps ts ds : List ValueType}
    {t : ValueType} {ws us : Words} {vs ys zs : List Value}
    {ls : List Mark} {pcs : List Nat} {stop pc floor : Nat} {c : Continuation α}

inductive Escape (st : Store α) (ps : List ValueType) (t : ValueType) (stop : Nat)
    (ls : List Mark) (pcs : List Nat) (vs : List Value) (us : Words) (pc : Nat) :
    Continuation α → Prop where
  | ret {v xs} : pc = stop → Encodes t (us ps.length) v →
      Escape st ps t stop ls pcs vs us pc (.Return st (v :: xs))
  | br {j : Nat} {l : Mark} {xs : List Value} : ls[j]? = some l → pc = pcs[j]?.getD 0 →
      Fits us ps.length (l.carried ++ l.saved)
        (xs.take l.carried.length ++ vs.drop (vs.length-l.saved.length)) →
      Escape st ps t stop ls pcs vs us pc (.Break j st (state ps us xs))

theorem Escape.before (h : Escape st ps t stop ls pcs ys us pc c)
    (shallow : Shallow ls floor) (hold : Holds floor vs ys) :
    Escape st ps t stop ls pcs vs us pc c := by
  cases h with
  | ret eq value => exact .ret eq value
  | br found eq fit =>
    refine .br found eq ?_
    rw [hold _ (shallow found)]
    exact fit

theorem Shallow.push {l : Mark} (h : Shallow ls floor) (enough : floor ≤ l.saved.length) :
    Shallow (l :: ls) l.saved.length := by
  intro j x eq
  cases j with
  | zero => simp at eq; subst x; exact Nat.le_refl _
  | succ j => exact (h (j := j) eq).trans enough

inductive Landing (st : Store α) (ps : List ValueType) (t : ValueType) (stop : Nat)
    (ls : List Mark) (pcs : List Nat) (floor : Nat) (vs : List Value)
    (last : Nat) (out : Option (List ValueType)) (us : Words) (pc : Nat) :
    Continuation α → Prop where
  | done {ds : List ValueType} {ys : List Value} : pc = last → out = some ds → Fits us ps.length ds ys → Holds floor vs ys →
      Landing st ps t stop ls pcs floor vs last out us pc (.Fallthrough st (state ps us ys))
  | jump {c : Continuation α} : Escape st ps t stop ls pcs vs us pc c →
      Landing st ps t stop ls pcs floor vs last out us pc c

structure Passage (m : Module) (im : Native.Image) (entry arity n : Nat)
    (body : List UInt8) (ps : List ValueType) (t : ValueType) (stop : Nat)
    (ls : List Mark) (floor off : Nat) (ts : List ValueType) (p : Program) where
  last : Nat
  out : Option (List ValueType)
  need : Program
  check : List Nat → Bool
  packed : Flat.Uniform p
  run : ∀ {pcs}, check pcs = true → Shallow ls floor →
    ∀ {e pos lim}, Ready m im e pos need lim →
    ∀ {ws vs}, Fits ws ps.length ts vs →
    ∀ {α : Type} {fuel : Nat} {st : Store α} {host : HostEnv α}, lim.allows fuel →
      exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel →
      ∃ us pc c, exec fuel m st (state ps ws vs) p host = c ∧
        Landing st ps t stop ls pcs floor vs last out us pc c ∧
        SegmentRun m im e pos entry arity ps.length n body pc off need ws us lim

#print axioms Escape.before
#print axioms Shallow.push

end LeanExe.X86.Native.Typed
