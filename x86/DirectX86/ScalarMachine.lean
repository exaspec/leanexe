module

public import DirectX86.FrameSlot
public import DirectX86.NumericRange
public import DirectX86.LocalState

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

def Operands (c : Context e X) (st : Store α) (ws : Words) (p : Nat)
    (left : UInt64) (right : Option UInt64) (y : Machine) :=
  InFrame c.alloc st ws p y ∧ y.a.gpr.get .rax = left.toBitVec ∧
    ∀ w, right = some w → y.a.gpr.get .rcx = w.toBitVec

def Computed (c : Context e X) (st : Store α) (ws : Words) (p : Nat) :
    Option UInt64 → Machine → Prop
  | some word => fun y => InFrame c.alloc st ws p y ∧ y.a.gpr.get .rax = word.toBitVec
  | none => Returned e.m c.view.image X c.site e.h c.origin st 3 []

def Calculates (c : Context e X) (action : Build Unit) (left : UInt64)
    (right output : Option UInt64) : Prop :=
  ∀ ⦃a b st ws y⦄, Seen c.view action a () b →
    Operands c st ws a.code.size left right y →
    Quiet X y (Computed c st ws b.code.size output)

theorem Calculates.instr {instr : Instr} {bytes : List UInt8}
    {eval : Table Gpr U64 → U64}
    (enc : bytes.map UInt8.toBitVec ∈ Bytes.portable instr)
    (effect : SetsKeepingDF instr .rax eval)
    (result : ∀ g : Table Gpr U64, g.get .rax = left.toBitVec →
      (∀ w, right = some w → g.get .rcx = w.toBitVec) → eval g = word.toBitVec) :
    Calculates c (raw bytes) left right (some word) := by
  rintro a b st ws y seen ⟨here,lhs,rhs⟩
  obtain ⟨slice,stop⟩ := seen.raw
  have cells := here.1.cells
  have run : Reaches X (fun r w => Computed c st ws b.code.size (some word) ⟨r,w,y.f⟩)
      1 y.a y.v := by
    refine Slot.step cells.text cells.low (slice.matches enc) here.2 fun _ _ _ _ _ =>
      effect _ _ _ _ fun f df => ?_
    rw [Reaches,stop]
    refine ⟨here.next (.of_keeps ?_) df rfl,?_⟩
    · intro g ne _
      simp [IntRegs.set,Table.get_set,ne]
    · simpa only [IntRegs.set,Table.get_set_self] using result y.a.gpr lhs rhs
  apply Quiet.reaches run
  exact fun _ _ h => h

theorem Calculates.identity :
    Calculates c (raw []) left right (some left) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  rw [seen.raw.2,List.length_nil,Nat.add_zero]
  exact Quiet.same ⟨here,lhs⟩

inductive ScalarResult (c : Context e X) (op : Wasm.Instruction) (st : Store α)
    (l : Locals) (vs : List Value) (dst : ValueType) (action : Build Unit)
    (left : UInt64) (right : Option UInt64) : Prop where
  | ok {word : UInt64} {val : Value}
      (step : Advances c op st l st {l with values := val::vs})
      (value : Encodes dst word val)
      (run : Calculates c action left right (some word))
  | zero (step : Fails c op st l .integerDivideByZero)
      (run : Calculates c action left right none)

theorem ScalarResult.progress
    (result : ScalarResult c op st l vs dst action left right)
    (vars : LocalsAt c.view ws l)
    (tail : Fits ws c.view.frame.locals.length ts vs) (height : base ≤ ts.length)
    (loaded : Quiet X y (Operands c st ws a.code.size left right))
    (body : Seen c.view action a () b)
    (save : Seen c.view (saveA (c.view.frame.locals.length+ts.length)) b () last) :
    Progress c op st l ws base (dst::ts) last.code.size y := by
  cases result with
  | ok step value run =>
    refine .next step (Nat.le_succ_of_le height) (loaded.thenDo fun _ ready => ?_)
    refine Quiet.thenDo (run body ready) ?_
    rintro z ⟨here,rax⟩
    refine Quiet.reaches (here.save save rfl c.room rax) ?_
    intro _ _ atPC
    refine ⟨_,?_,atPC,vars.above (Nat.le_add_right ..) _,tail.push value⟩
    intro j lt
    rw [put,ite_eq_right (by omega)]
  | zero step run =>
    exact .trap step rfl (loaded.thenDo fun _ ready => run body ready)

#print axioms Calculates.instr
#print axioms ScalarResult.progress

end LeanExe.X86.Execution.Sim
