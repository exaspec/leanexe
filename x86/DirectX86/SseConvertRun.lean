module

public import DirectX86.SseConvertOp
public import DirectX86.SseGpr

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

variable {src dst : Bool}

theorem runGpr {y : FloatResult (width dst)} (std : (simd r.user).standard)
    (k : Q () {r with gpr := r.gpr.set .rax (y.value.zext 64), mxcsr := r.mxcsr.flagging y.raised} x) :
    s.Runs (putGpr dst y) r x Q := by
  unfold putGpr computeLanes computeLanesOn
  refine .bind (.bind (.done rfl ?_))
  simp only [show (width dst == 16) = false by cases dst <;> rfl, Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  refine .bind (.done rfl ?_)
  simp only [List.flatten_nil,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine .bind (exceptions _ std (.done rfl ?_))
  have eq : Bits.splice 0#64 0 y.value = y.value.zext 64 := by
    simp [Bits.splice,Bits.slice,Bits.zext]
  change s.Runs (Sem.setGpr .rax (Bits.splice 0#64 0 y.value)) _ _ _
  rw [eq]
  exact .done rfl k

theorem resultXmm {op : IntRegs → SIMD → FloatResult (width dst)}
    (unit : i.unit = .simd .legacy)
    (step : ∀ (s : WpEnv) (r : Regs), i.exec s.env r =
      putLane dst (op (intRegs r.user) (simd r.user)) s.env r) :
    Evaluates i a f (fun b u => b = a ∧ low u dst 0 = (op a f).value) := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch unit ok (equivalent (step s r) ?_)
  let y := op (intRegs r.user) (simd r.user)
  refine runPut std fun out eq => ⟨rfl,intRegs r.user,
    ⟨r.vec.set 0 out,r.mxcsr.flagging y.raised⟩,rfl,.refl,rfl,rfl,std,rfl,?_⟩
  simp only [low,Table.get_set_self]
  exact eq

def fromValue (src dst : Bool) (a : IntRegs) (f : SIMD) :=
  applyAt src dst (sourceGpr src dst) ((a.gpr.get .rax).zext (width src)) f.mxcsr 0

def toValue (src dst : Bool) (f : SIMD) :=
  applyAt src dst (targetGpr src dst) (low f src 0) f.mxcsr 0

def castValue (src : Bool) (_ : IntRegs) (f : SIMD) :=
  applyAt src (!src) (.float (ieee src) (ieee (!src))) (low f src 0) f.mxcsr 0

theorem cvt_run (src dst : Bool) :
    Evaluates (cvt src dst) a f (fun b u => b = a ∧ low u dst 0 = (fromValue src dst a f).value) :=
  resultXmm (op := fromValue src dst) (by cases src <;> cases dst <;> rfl) (cvt_sem src dst)

theorem cast_run (src : Bool) :
    Evaluates (castFloat src) a f (fun b u => b = a ∧ low u (!src) 0 = (castValue src a f).value) :=
  resultXmm (op := castValue src) (by cases src <;> rfl) (cast_sem src)

theorem cvtt_run (src dst : Bool) :
    Evaluates (cvtt src dst) a f (fun b u =>
      b = a.set .rax ((toValue src dst f).value.zext 64) ∧ u.vec = f.vec) := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch (by cases src <;> cases dst <;> rfl) ok (equivalent (cvtt_sem src dst s r) ?_)
  let y := toValue src dst (simd r.user)
  refine runGpr std ⟨rfl,_,⟨r.vec,r.mxcsr.flagging y.raised⟩,rfl,
    keepA _ _,rfl,rfl,std,rfl,rfl⟩

#print axioms cvt_run
#print axioms cvtt_run
#print axioms cast_run

end LeanExe.X86.Execution.SSE
