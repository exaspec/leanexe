module

public import DirectX86.FixedCode

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

attribute [x86_code] nil cons append block loop branch choose true_and and_true ite_self implies_true
  fixedWidth Depth.permits exists_const decide_eq_true_eq Nat.zero_le
@[x86_code low] theorem instruction (op : Wasm.Instruction) :
    Op op ↔ fixedWidth op = true ∧
      ∃ d, Depth.permits (fun _ => 0) 0 (Syntax.check fixedWidth d) op = true := Iff.rfl

variable {S : List Sig} {Γ : List Ty} {t : Ty} {p : Program}

@[x86_code] theorem scale (k : Nat) : Code (scaleCode k) := by
  simp only [scaleCode, x86_code]

@[x86_code] theorem div (k : Nat) : Code (divCode k) := by
  simp only [divCode, x86_code]

@[x86_code] theorem bin (op : BinOp) (base : Nat) : Code (op.code base) := by
  cases op <;> exact ⟨2,rfl⟩

@[x86_code] theorem cmp (op : CmpOp) : Op op.instr := by cases op <;> exact simple rfl rfl

@[x86_code] theorem fbin (op : FBinOp) : Op op.instr := by cases op <;> exact simple rfl rfl

@[x86_code] theorem fcmp (op : FCmpOp) : Op op.instr := by cases op <;> exact simple rfl rfl

@[x86_code] theorem fbin32 (op : FBinOp) : Op op.instr32 := by cases op <;> exact simple rfl rfl

@[x86_code] theorem fcmp32 (op : FCmpOp) : Op op.instr32 := by cases op <;> exact simple rfl rfl

@[x86_code] theorem unary (op : FUnOp) : Code (op.code p) ↔ Code p := by
  cases op <;> simp only [FUnOp.code, x86_code]

@[x86_code] theorem unary32 (op : F32UnOp) : Code (op.code p) ↔ Code p := by
  cases op <;> simp only [F32UnOp.code, x86_code]

@[x86_code] theorem toFloat (op : ToFloat) : Code op.code := by cases op <;> exact ⟨1,rfl⟩

@[x86_code] theorem toFloat32 (op : ToFloat32) : Code op.code := by cases op <;> exact ⟨1,rfl⟩

@[x86_code] theorem toWord (op : ToWord) : Op op.instr := by cases op <;> exact simple rfl rfl

@[x86_code] theorem toWord32 (op : ToWord32) : Code op.code := by cases op <;> exact ⟨1,rfl⟩

@[x86_code] theorem load (h loc : Nat) (ts : List ValueType) : Code (loadCode h loc ts) := by
  induction ts generalizing loc <;> simp only [loadCode, x86_code, *]

@[x86_code] theorem store (h loc : Nat) (ts : List ValueType) : Code (storeCode h loc ts) := by
  induction ts generalizing loc <;> simp only [storeCode, x86_code, *]

@[x86_code] theorem params (h loc : Nat) (ts : List Ty) : Code (storeParamsCode h loc ts) := by
  induction ts generalizing loc <;> simp_all only [storeParamsCode, x86_code]

@[x86_code] theorem paramCopy (h loc : Nat) (ts : List ValueType) :
    Code (paramCopyCode h loc ts) := by
  induction ts generalizing loc with
  | nil => exact nil
  | cons t ts ih => cases t <;> simp only [paramCopyCode, ih, x86_code]

@[x86_code] theorem release (t : Ty) (src : Nat) : Code (releaseCode t src) := by
  induction t generalizing src <;> simp only [releaseCode, x86_code, *]

@[x86_code] theorem releaseOne (ctx : List Ty) (slots : List Slot) (i : Nat) :
    Code (releaseVar ctx slots i) := by
  unfold releaseVar
  split <;> simp only [x86_code]

@[x86_code] theorem releaseSome (ctx : List Ty) (slots : List Slot) (sel : Nat → Bool) :
    Code (releaseWhere ctx slots sel) :=
  parts (releaseOne ctx slots)

@[x86_code] theorem args {n : Nat} (f : Fin n → Program) :
    Code (argsCode f) ↔ ∀ i, Code (f i) := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => nil⟩
  | succ n ih =>
    rw [argsCode, append, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

@[x86_code] theorem depends (c : Prop) [Decidable c] (yes : c → Program) (no : ¬c → Program) :
    Code (dite c yes no) ↔ (∀ h, Code (yes h)) ∧ (∀ h, Code (no h)) := by
  by_cases h : c <;> simp [h]

#print axioms unary32
#print axioms releaseSome

end LeanExe.X86.Execution.Sim.Fixed
