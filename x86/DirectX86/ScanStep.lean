module

public import DirectX86.StackRange
public import DirectX86.PlainList

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

structure Scan where
  step : Instruction → Slot.State → Build (ForInStep Slot.State)
  finish : Slot.State → Build (Option Stack)

def Scan.run (r : Scan) (s : Stack) (prog : Program) : Build (Option Stack) :=
  forIn prog (none,s) r.step >>= r.finish

def more (s : Stack) : ForInStep Slot.State := .yield (none,s)
def stop (s : Stack) : ForInStep Slot.State := .done (some none,s)

def lookup (ls : List Target) (n : Nat) (x : Build (ForInStep Slot.State))
    (k : Target → Build (ForInStep Slot.State)) : Prop :=
  (∃ t, ls[n]? = some t ∧ x = k t) ∨ ∃ e, x = throw e

structure Rules (m : Module) (f : Frame) (d : Nat) (ls : List Target) (base : Nat)
    (r : Scan) : Prop where
  grows : ∀ i x, Stays body (r.step i x)
  done : ∀ s, r.finish (some none,s) = pure none
  next : ∀ s, r.finish (none,s) = pure (some s)
  stable : ∀ x, Stays body (r.finish x)
  plain : ∀ i s, Slot.straight i = true →
    r.step i (none,s) = (do return more (← Native.plain m f base s i))
  unreachable : ∀ s, r.step .unreachable (none,s) = (do fault f 1; return stop s)
  ret : ∀ s, r.step .ret (none,s) =
    (do branch f base s ⟨f.returned, 0, f.results.reverse⟩; return stop s)
  br : ∀ n s, lookup ls n (r.step (.br n) (none,s)) fun dst => do
    branch f base s dst
    return stop s
  br_if : ∀ n s, lookup ls n (r.step (.br_if n) (none,s)) fun dst => do
    let done ← fresh
    let rem ← exitIfZero f base s done
    branch f base rem dst
    mark done
    return more rem
  block : ∀ pa ra code ps rs s, r.step (.block pa ra code ps rs) (none,s) = (do
    checkBlock pa ra ps rs
    let l ← fresh
    let t ← sequence m f d (⟨l,s.length,rs.reverse⟩ :: ls) s code
    mark l
    checkEnd (rs.reverse ++ s) t
    return more (rs.reverse ++ s))
  loop : ∀ pa ra code ps rs s, r.step (.loop pa ra code ps rs) (none,s) = (do
    checkBlock pa ra ps rs
    let l ← fresh
    mark l
    let t ← sequence m f d (⟨l,s.length,[]⟩ :: ls) s code
    checkEnd (rs.reverse ++ s) t
    return more (rs.reverse ++ s))
  iff : ∀ pa ra yes no ps rs s, r.step (.iff pa ra yes no ps rs) (none,s) = (do
    checkBlock pa ra ps rs
    let alt ← fresh
    let done ← fresh
    let rem ← exitIfZero f base s alt
    let inner := Target.mk done rem.length rs.reverse :: ls
    let expected := rs.reverse ++ rem
    checkEnd expected (← sequence m f d inner rem yes)
    jump done
    mark alt
    checkEnd expected (← sequence m f d inner rem no)
    mark done
    return more expected)

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}
variable {d base : Nat} {ls : List Target} {s t : Stack} {prog : Program}
    {out : Option Stack} {op : Instruction}

open Stays in
theorem scan (m : Module) (f : Frame) (d : Nat) (ls : List Target) (s : Stack) (prog : Program) :
    ∃ r, sequence m f (d+1) ls s prog = r.run s prog ∧ Rules m f d ls s.length r := by
  rw [sequence.eq_2]
  refine ⟨⟨_,_⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    dsimp only
    with_reducible (repeat' first
      | apply sequence_t | apply branch_t | apply exit_t | apply end_t | apply block_t
      | apply fault_t | apply plain_t | span_step | (intro) | split)
  · intro; rfl
  · intro; rfl
  · intro x; dsimp only; with_reducible (repeat' first | apply Stays.ret | split)
  · intro i st plain
    cases i <;> first | rfl | contradiction
  · intro; rfl
  · intro; rfl
  · intro n st
    dsimp only
    split
    · exact .inl ⟨_, by assumption, rfl⟩
    · exact .inr ⟨_,rfl⟩
  · intro n st
    dsimp only
    split
    · exact .inl ⟨_, by assumption, rfl⟩
    · exact .inr ⟨_,rfl⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

#print axioms scan

end LeanExe.X86.Native.Interval
