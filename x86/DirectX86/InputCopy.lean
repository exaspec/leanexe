module

public import DirectX86.EntryRule
public import DirectX86.StackRange

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}
variable {v : View} {start stop size debit ret : Nat} {last : Builder} {exitStack : Option Stack}
  {F : Allocation e.m v.image X s e.h origin size debit stop}

def Initialized (F : Allocation e.m v.image X s e.h origin size debit stop)
    (st : Store α) (fn : Wasm.Function) (args : List Value) (p : Nat) (y : Machine) :=
  ∃ ws, InFrame F st ws p y ∧ LocalsAt v ws (fn.toLocals args)

def Copies (e : Fuel.Env α) (X : Setting) (fn : Wasm.Function) : Prop :=
  ∀ {v : View} {size debit stop s origin} {F : Allocation e.m v.image X s e.h origin size debit stop}
    {a b st ws y args}, v.frame.locals = fn.params ++ fn.locals → v.frame.locals.length ≤ v.slots →
    Seen v (fillLocals fn) a () b → v.slots ≤ size/8 → Encoding.Spec.Validity.Types fn.locals →
    typed args fn.params → fn.params.length ≤ s.count →
    InFrame F st ws a.code.size y → y.a.gpr.get .rsi = s.vector → VectorAt X y.v s.vector args →
    Quiet X y (Initialized (e := e) (v := v) F st fn args b.code.size)

theorem Copies.direct (which : directFrame fn = true) : Copies e X fn := by
  intro view size debit stop s origin F a b st ws y args locals cap seen room valid types len here src inputs
  have fit := Nat.le_trans cap room
  rw [locals,List.length_append] at fit
  obtain ⟨us,values,run⟩ := here.direct seen rfl which valid src inputs types.length
    (types.length ▸ len) (by omega) room
  have full : typed (args ++ fn.locals.map ValueType.zero) view.frame.locals :=
    locals.symm ▸ types.append (typed.zero valid)
  intro β host
  exact Quiet.reaches run (fun _ _ finish => ⟨us,finish,full,values⟩) host

theorem Entry.capacity
    (entry : Entry e im X s (e.m.imports.length+j) st args origin)
    (found : e.m.funcs[j]? = some fn) :
    fn.params.length ≤ s.count ∧ fn.results.length ≤ s.count := by
  obtain ⟨ty,sig,_,room⟩ := entry.ready.fits
  simp only [Execution.signature, Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte,
    Nat.add_sub_cancel_left,found,Option.map_some,Option.some.injEq] at sig
  subst ty
  exact Nat.max_le.mp room

theorem initial_stack
    (run : StackCode v m fn start stop a last exitStack) :
    Running v m last.code.size ws [] [] fn.body a.code.size := by
  have head : returnsTo v.frame fn = rootTarget v := by
    simp only [returnsTo,rootTarget,run.results]
  have seen := run.body
  rw [head] at seen
  refine ⟨_,_,_,_,[],.root run.toEdges.departures.normal,Nat.le_refl _,.nil,
    .pass (seen.pending (d := 4095)) ?_ (.inl rfl)⟩
  intro t h
  rw [run.results,run.endStack t h]

#print axioms Copies.direct
#print axioms Entry.capacity
#print axioms initial_stack

end LeanExe.X86.Execution.Sim
