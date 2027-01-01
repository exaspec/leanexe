module

public import LeanExe.PTX.Translate
public import LeanExe.ProofKit.F64Bits

@[expose] public section

namespace LeanExe.PTX

def BinF64.eval : BinF64 → Float → Float → Float
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

theorem BinF64.bits (op : BinF64) (x y : Float) :
    op.apply x.toBits y.toBits = (op.eval x y).toBits := by
  cases op
  · exact (ProofKit.F64Bits.toBits_add _ _).symm
  · exact (ProofKit.F64Bits.toBits_sub _ _).symm
  · exact (ProofKit.F64Bits.toBits_mul _ _).symm

theorem Val64.float_ofResult (x : Float) : (ofResult x.toBits).float = some x.toBits := by
  have h := ProofKit.F64Bits.toBits_canonical x
  unfold ofResult
  split <;> rename_i test <;> simp [test] at h
  · exact congrArg some h
  · rfl

def Local.f64 (l : Local) (r : Nat) := (l.r64 r).bind Val64.float

theorem Local.f64_of_word {l : Local} {r : Nat} {x : Float}
    (h : l.r64 r = some (.word x.toBits)) : l.f64 r = some x.toBits := by
  rw [f64, h]
  rfl

theorem Local.f64_of_result {l : Local} {r : Nat} {x : Float}
    (h : l.r64 r = some (.ofResult x.toBits)) : l.f64 r = some x.toBits := by
  rw [f64, h]
  exact Val64.float_ofResult x

theorem Runs.f64 {s : Shape} {o : Oracle} {l : Local} {op : BinF64}
    {d a b : Nat} {x y : Float} {P : Local → Prop} {tail : List Stmt}
    (hr : l.returned = false) (ha : l.f64 a = some x.toBits) (hb : l.f64 b = some y.toBits)
    (next : Runs s o (l.set64 d (.ofResult (op.eval x y).toBits)) tail P) :
    Runs s o l (inst (.binF64 op d a b) :: tail) P := by
  refine Runs.next (Runs.step (l' := l.set64 d (.ofResult (op.eval x y).toBits)) hr ?_ hr rfl) next
  intro evs
  unfold Local.f64 at ha hb
  simp [Instr.exec,ha,hb,op.bits]

#print axioms Runs.f64

end LeanExe.PTX
