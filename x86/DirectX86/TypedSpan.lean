module

public import DirectX86.TypedStack

/-! Each checked fragment supplies a continuation on the typed Wasm
stack and a path across the actual instructions at the same time. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def state (ps : List ValueType) (ws : Words) (vs : List Value) : Locals :=
  ⟨params ps ws, [], vs⟩

def Runs (text : List Byte) (n off last : Nat) (ws us : Words) : Prop :=
  ∀ {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView},
    At X base text sp n ws off a v → Path X (Arrived X base text sp n us last a v) a v

theorem Fits.length {ws : Words} {k : Nat} {ts vs} (h : Fits ws k ts vs) :
    vs.length = ts.length := by
  induction h <;> simp_all

/-- The bottom n values are available to the enclosing construct. -/
def Holds (n : Nat) (vs ys : List Value) : Prop :=
  ∀ j, j ≤ n → vs.drop (vs.length-j) = ys.drop (ys.length-j)

namespace Holds

variable {d e : Nat} {vs ys zs : List Value} {v : Value}

theorem refl : Holds d vs vs := fun _ _ => rfl

theorem trans (l : Holds d vs ys) (r : Holds e ys zs) : Holds (min d e) vs zs :=
  fun i h => (l i (by omega)).trans (r i (by omega))

theorem pop (len : d ≤ vs.length) : Holds d (v :: vs) vs := by
  intro j small
  rw [List.length_cons, show vs.length + 1 - j = vs.length - j + 1 by omega,
    List.drop_succ_cons]

theorem push (len : d ≤ ys.length) (h : Holds d vs ys) : Holds d vs (v :: ys) :=
  fun j small => (h j small).trans (pop len j small).symm

theorem change (len : d ≤ vs.length) {w : Value} : Holds d (v :: vs) (w :: vs) :=
  push len (pop len)

theorem pair (len : d ≤ vs.length) {u w : Value} : Holds d (u :: v :: vs) (w :: vs) := by
  have first : Holds d (u :: v :: vs) (v :: vs) := pop (by simp; omega)
  exact fun j small => (first j small).trans (change len j small)

end Holds

def Span (text : List Byte) (ps : List ValueType) (n off last : Nat)
    (ts ds : List ValueType) (p : Program) (floor depth : Nat) : Prop :=
  ∀ {ws vs}, Fits ws ps.length ts vs → ∃ us ys, Fits us ps.length ds ys ∧ Holds floor vs ys ∧
    (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α) (q : Program),
      exec (fuel+depth+1) m st (state ps ws vs) (p ++ q) host =
        exec (fuel+depth+1) m st (state ps us ys) q host) ∧
    Runs text n off last ws us

variable {ws us xs : Words} {n off mid last : Nat} {text : List Byte}
    {f g d e : Nat} {ps ts ds rs : List ValueType} {p q : Program} {op : Instruction}

theorem Runs.refl : Runs text n off off ws ws := by
  intro X base sp a v start
  exact .done ⟨start, fun _ _ _ => rfl, .refl⟩

theorem Runs.join (first : Runs text n off mid ws us) (next : Runs text n mid last us xs) :
    Runs text n off last ws xs := by
  intro X base sp a v start
  refine (first start).bind ?_
  rintro b w ⟨pc, regs, before⟩
  refine (next pc).bind ?_
  rintro c z ⟨here, kept, writes⟩
  exact .done ⟨here, regs.trans kept, before.trans writes⟩

theorem Span.empty : Span text ps n off off ts ts [] ts.length 0 :=
  fun {_ _} valid => ⟨_, _, valid, Holds.refl, fun _ _ _ _ _ => rfl, Runs.refl⟩

theorem Span.one (step : ∀ {ws vs}, Fits ws ps.length ts vs →
    ∃ us ys, Fits us ps.length ds ys ∧ Holds f vs ys ∧
      (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α),
        execOne (fuel+d+1) m st (state ps ws vs) op host =
          .Fallthrough st (state ps us ys)) ∧ Runs text n off last ws us) :
    Span text ps n off last ts ds [op] f d := by
  intro ws vs valid
  obtain ⟨us, ys, fits, kept, eval, path⟩ := step valid
  refine ⟨us, ys, fits, kept, ?_, path⟩
  intro α fuel m st host q
  rw [List.singleton_append, exec, eval]

theorem Span.more (pre : Span text ps n off mid ts ds p f d) (small : d ≤ e) :
    Span text ps n off mid ts ds p f e := by
  intro ws vs valid
  obtain ⟨us, ys, ok, kept, eval, path⟩ := pre valid
  refine ⟨us, ys, ok, kept, ?_, path⟩
  intro α fuel m st host q
  specialize eval (fuel+e-d) m st host q
  rwa [show fuel+e-d+d = fuel+e by omega] at eval

theorem Span.append (pre : Span text ps n off mid ts ds p f d)
    (post : Span text ps n mid last ds rs q g e) :
    Span text ps n off last ts rs (p ++ q) (min f g) (max d e) := by
  intro ws vs valid
  obtain ⟨us, ys, ok, left, eval, a⟩ := pre.more (Nat.le_max_left _ e) valid
  obtain ⟨xs, zs, fit, right, run, b⟩ := post.more (Nat.le_max_right d _) ok
  refine ⟨xs, zs, fit, left.trans right, ?_, a.join b⟩
  intro α fuel m st host rest
  rw [List.append_assoc, eval, run]

#print axioms Span.one
#print axioms Span.append

end LeanExe.X86.Native.Typed
