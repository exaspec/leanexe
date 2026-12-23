module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem unaryFloat {A B : Type} {arg : A → Value} {res : B → Value} {u v : ValueType}
    (input : ∀ {x}, hasType x u → ∃ w, x = arg w)
    (output : ∀ y, hasType (res y) v)
    (act : A → B)
    (one : ∀ (st : Store α) ps ls w base,
      execOne (n+1) e.m st ⟨ps,ls,arg w :: base⟩ op e.h.env =
        .Fallthrough st ⟨ps,ls,res (act w) :: base⟩)
    (absent : evalScalarFloat0? op = none)
    (rule : ∀ w, evalScalarFloat1? op (arg w) = some (res (act w))) :
    Checks e (n+1) f op [u] [v] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,eq,tx⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨w,rfl⟩ := input tx
  rw [one]
  exact .fall ok loc (Stack.push (output _)) (.single (.scalarFloat1 absent (rule w))
      (sig := by
        left
        have opRule := rule w
        apply change_instruction
        rintro i rfl
        contradiction))

local macro "unary_step " ty:ident " => " rule:term : tactic => `(tactic| (
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,eq,tx⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨v,tag⟩ := $ty tx
  subst x
  rw [execOne.eq_def]
  exact .fall ok loc (Stack.push trivial) (.single $rule)))

set_option maxHeartbeats 1100000 in
theorem Checks.unary {u v} (valid : Encoding.Spec.Validity.Unary op u v) :
    Checks e (n+1) f op [u] [v] := by
  cases valid with
  | eqz => unary_step type_i32 => (.eqz rfl)
  | eqzI64 => unary_step type_i64 => (.eqzI64 rfl)
  | wrapI64 => unary_step type_i64 => .wrapI64
  | extendUI32 => unary_step type_i32 => .extendUI32
  | f32Nearest =>
    exact unaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial) f32Nearest
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f32Sqrt =>
    exact unaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial) f32Sqrt
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f64Sqrt =>
    exact unaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial) f64Sqrt
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f64Abs =>
    exact unaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial) f64Abs
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f32Abs =>
    exact unaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial) f32Abs
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f64ConvertI64U =>
    exact unaryFloat type_i64 (res := .f64) (v := .f64) (fun _ => trivial) f64ConvertI64U
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f32ConvertI32S =>
    exact unaryFloat type_i32 (res := .f32) (v := .f32) (fun _ => trivial) f32ConvertI32S
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f32ConvertI64U =>
    exact unaryFloat type_i64 (res := .f32) (v := .f32) (fun _ => trivial) f32ConvertI64U
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | i32TruncSatF32S =>
    exact unaryFloat type_f32 (res := .i32) (v := .i32) (fun _ => trivial) i32TruncSatF32S
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | i64TruncSatF32U =>
    exact unaryFloat type_f32 (res := .i64) (v := .i64) (fun _ => trivial) i64TruncSatF32U
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | i64TruncSatF64U =>
    exact unaryFloat type_f64 (res := .i64) (v := .i64) (fun _ => trivial) i64TruncSatF64U
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | extend8S => unary_step type_i32 => .extend8S
  | f32DemoteF64 =>
    exact unaryFloat type_f64 (res := .f32) (v := .f32) (fun _ => trivial) f32DemoteF64
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f64PromoteF32 =>
    exact unaryFloat type_f32 (res := .f64) (v := .f64) (fun _ => trivial) f64PromoteF32
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | i32ReinterpretF32 =>
    exact unaryFloat type_f32 (res := .i32) (v := .i32) (fun _ => trivial) (fun x => x)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | i64ReinterpretF64 =>
    exact unaryFloat type_f64 (res := .i64) (v := .i64) (fun _ => trivial) (fun x => x)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f32ReinterpretI32 =>
    exact unaryFloat type_i32 (res := .f32) (v := .f32) (fun _ => trivial) (fun x => x)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)
  | f64ReinterpretI64 =>
    exact unaryFloat type_i64 (res := .f64) (v := .f64) (fun _ => trivial) (fun x => x)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl)

#print axioms Checks.unary

end LeanExe.X86.Execution.Fuel
