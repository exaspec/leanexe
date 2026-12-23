module

public import DirectX86.ScalarMachine
public import DirectX86.SourceOperands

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

variable {action : Build Unit} {scalarOp : Scalar} {src dst : ValueType}
    {left word : UInt64} {right output : Option UInt64} {w : UInt64} {first last : Builder}

def UsesScalar (c : Context e X) (op : Wasm.Instruction) (s : Scalar) :=
  ∀ base ts, (plain e.m c.view.frame base ts op : Build Stack) =
    numeric c.view.frame base ts s

theorem Handles.unary (s : Scalar) (which : UsesScalar c op s)
    (arity : s.binary = false) (ok : Interval.Stays.ScalarOK s)
    (rule : ∀ st ps ls vs v, hasType v s.arg →
      ScalarResult c op st ⟨ps,ls,v::vs⟩ vs s.result s.emit (bits v) none) :
    Handles c op := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen _ start
  rw [which] at seen
  obtain ⟨tail,p,q,r,stack,level,rfl,read,second,emit,save⟩ := seen.numeric ok
  simp only [arity,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append] at stack second
  obtain ⟨_,rfl⟩ := second.pure
  subst ts
  have fit : Fits _ _ (s.arg::tail) vs := start.fit
  cases fit with
  | @cons _ _ v us enc rest =>
    refine (rule st ps ls us v (encodes_type enc)).progress start.vars rest level ?_ emit save
    apply Quiet.reaches (start.here.getA read rfl c.room)
    rintro _ _ ⟨here,rax⟩
    exact ⟨here,by rw [enc.word]; exact rax,fun w h => by contradiction⟩

theorem Handles.binary (s : Scalar) (which : UsesScalar c op s)
    (arity : s.binary = true) (ok : Interval.Stays.ScalarOK s)
    (rule : ∀ st ps ls vs v w, hasType v s.arg → hasType w s.arg →
      ScalarResult c op st ⟨ps,ls,w::v::vs⟩ vs s.result s.emit (bits v) (some (bits w))) :
    Handles c op := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen _ start
  rw [which] at seen
  obtain ⟨tail,p,q,r,stack,level,rfl,read,second,emit,save⟩ := seen.numeric ok
  simp only [arity,↓reduceIte,List.cons_append,List.nil_append] at stack second
  subst ts
  have fit : Fits _ _ (s.arg::s.arg::tail) vs := start.fit
  cases fit with
  | @cons _ _ w _ rhs rest =>
    cases rest with
    | @cons _ _ v us lhs rest =>
      refine (rule st ps ls us v w (encodes_type lhs) (encodes_type rhs)).progress
        start.vars rest level ?_ emit save
      have run : Reaches X (fun a mem => Operands c st ws q.code.size (bits v) (some (bits w))
          ⟨a,mem,y.f⟩) 2 y.a y.v := by
        refine (start.here.getA read rfl c.room).bind (k := 1) ?_
        rintro b u ⟨here,rax⟩
        refine (here.getC second rfl c.room).mono ?_
        rintro d t ⟨next,rcx,keep⟩
        refine ⟨next,?_,?_⟩
        · rw [lhs.word]
          exact keep.trans rax
        · rintro word eq
          obtain rfl := Option.some.inj eq
          rw [rhs.word,List.length_cons,← Nat.add_assoc]
          exact rcx
      apply Quiet.reaches run
      exact fun _ _ hit => hit

#print axioms Handles.unary
#print axioms Handles.binary

end LeanExe.X86.Execution.Sim
