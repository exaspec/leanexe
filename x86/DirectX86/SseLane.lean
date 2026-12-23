module

public import DirectX86.SseMove

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def shape (wide : Bool) : _root_.X86.Insn.Shape := ⟨.legacy,.v128,if wide then .b64 else .b32,.none⟩

def putLane (wide : Bool) (y : FloatResult (width wide)) : Sem Unit := do
  let upper ← readVec 128 0
  let result ← computeLanes .mxcsr [0] upper fun _ _ => y
  writeScalar (shape wide) 0 result

def ScalarOp (wide : Bool) := Mxcsr → Bits (width wide) → Bits (width wide) → FloatResult (width wide)

def Lane (wide : Bool) (i : Instr) (v : VReg) (op : ScalarOp wide) :=
  i.unit = .simd .legacy ∧ ∀ (s : WpEnv) (r : Regs),
    i.exec s.env r = putLane wide (op r.mxcsr
      (low (simd r.user) wide 0) (low (simd r.user) wide v)) s.env r

theorem width_limit (wide : Bool) : width wide ≤ 128 := by cases wide <;> decide

theorem normalized (std : f.standard) :
    f.mxcsr = { Mxcsr.initial with raised := f.mxcsr.raised } := by
  unfold SIMD.standard at std
  exact (congrArg (fun m : Mxcsr => {m with raised := f.mxcsr.raised}) std)

theorem runPut {y : FloatResult (width wide)} (std : (simd r.user).standard)
    (k : ∀ out : Bits 512, out.zext (width wide) = y.value →
      Q () { r with vec := r.vec.set 0 out, mxcsr := r.mxcsr.flagging y.raised } x) :
    s.Runs (putLane wide y) r x Q := by
  unfold putLane
  refine .bind (.done rfl ?_)
  let upper := (r.vec.get 0).zext 128
  have put : s.Runs (computeLanes .mxcsr [0] upper (fun _ _ => y)) r x
      (fun bits r' x' => s.Runs (writeScalar (shape wide) 0 bits) r' x' Q) := by
    unfold computeLanes computeLanesOn
    refine .bind (.done rfl ?_)
    simp only [show (width wide == 16) = false by cases wide <;> rfl, Bool.false_and,
      Bool.false_eq_true,↓reduceIte]
    refine .bind (.done rfl ?_)
    simp only [List.flatten_nil,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine .bind (exceptions _ std (.done rfl ?_))
    have writeOk : s.Runs (writeVec .legacy 0 (upper.splice 0 y.value))
        { r with mxcsr := r.mxcsr.flagging y.raised } x Q := by
      refine write _ _ fun out eq => k out ?_
      rw [← lower out (width_limit wide),eq,splice_low _ _ (width_limit wide) (Nat.le_refl _)]
      exact BitVec.setWidth_eq _
    apply equivalent _ writeOk
    cases wide <;> rfl
  exact .bind put

theorem Lane.run {op : ScalarOp wide} (lane : Lane wide i v op) :
    Evaluates i a f (fun b u => b = a ∧ low u wide 0 =
      (op f.mxcsr (low f wide 0) (low f wide v)).value) := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch lane.1 ok (equivalent (lane.2 s r) ?_)
  let y := op r.mxcsr (low (simd r.user) wide 0) (low (simd r.user) wide v)
  refine runPut std fun out eq => ⟨rfl,intRegs r.user,
    ⟨r.vec.set 0 out,r.mxcsr.flagging y.raised⟩,rfl,.refl,rfl,rfl,std,rfl,?_⟩
  simp only [low,Table.get_set_self]
  exact eq

#print axioms Lane.run

end LeanExe.X86.Execution.SSE
