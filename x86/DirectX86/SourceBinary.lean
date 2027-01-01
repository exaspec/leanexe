module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem binaryFloat {A B : Type} {arg : A → Value} {res : B → Value} {u v : ValueType}
    (input : ∀ {x}, hasType x u → ∃ w, x = arg w)
    (output : ∀ y, hasType (res y) v) (act : A → A → B)
    (one : ∀ (st : Store α) ps ls x y base,
      execOne (n+1) e.m st ⟨ps,ls,arg y :: arg x :: base⟩ op e.h.env =
        .Fallthrough st ⟨ps,ls,res (act x y) :: base⟩)
    (absent : evalScalarFloat0? op = none)
    (pair : ∀ y, evalScalarFloat1? op (arg y) = none)
    (rule : ∀ x y, evalScalarFloat2? op (arg x) (arg y) = some (res (act x y))) :
    Checks e (n+1) f op [u,u] [v] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,y,eq,tx,ty⟩ := args.pair
  change vs = _ at eq
  subst vs
  obtain ⟨a,hx⟩ := input tx
  obtain ⟨b,hy⟩ := input ty
  subst x y
  rw [one]
  exact .fall ok loc (Stack.push (output _))
    (.single (.scalarFloat2 absent (pair a) (rule b a))
      (sig := by
        left
        have opRule := rule b a
        apply change_instruction
        rintro i rfl
        contradiction))

theorem Checks.divUI64 : Checks e (n+1) f .divUI64 [.i64,.i64] [.i64] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,y,eq,tx,ty⟩ := args.pair
  change vs = _ at eq
  subst vs
  obtain ⟨a,hx⟩ := type_i64 tx
  obtain ⟨b,hy⟩ := type_i64 ty
  subst x y
  by_cases zero : a = 0
  · subst a
    simp only [execOne.eq_def,↓reduceIte]
    exact .trap .integerDivideByZero (.single .divUI64Zero)
  · simp only [execOne.eq_def,ite_eq_right zero]
    exact .fall ok loc (Stack.push trivial) (.single (.divUI64 zero))

theorem Checks.remUI64 : Checks e (n+1) f .remUI64 [.i64,.i64] [.i64] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,y,eq,tx,ty⟩ := args.pair
  change vs = _ at eq
  subst vs
  obtain ⟨a,hx⟩ := type_i64 tx
  obtain ⟨b,hy⟩ := type_i64 ty
  subst x y
  by_cases zero : a = 0
  · subst a
    simp only [execOne.eq_def,↓reduceIte]
    exact .trap .integerDivideByZero (.single .remUI64Zero)
  · simp only [execOne.eq_def,ite_eq_right zero]
    exact .fall ok loc (Stack.push trivial) (.single (.remUI64 zero))

local macro "binary_step " read:ident " => " rule:term : tactic => `(tactic| (
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨x,y,eq,tx,ty⟩ := args.pair
  change vs = _ at eq
  subst vs
  obtain ⟨a,hx⟩ := $read tx
  obtain ⟨b,hy⟩ := $read ty
  subst x y
  rw [execOne.eq_def]
  exact .fall ok loc (Stack.push trivial) (.single $rule)))

set_option maxHeartbeats 1500000 in
theorem Checks.binary {u v} (valid : Encoding.Spec.Validity.Binary op u v)
    (allowed : Native.scalarInstruction op = true) :
    Checks e (n+1) f op [u,u] [v] := by
  cases valid with
  | f64x2Add | f64x2Sub | f64x2Mul => simp [Native.scalarInstruction] at allowed
  | eq => binary_step type_i32 => (.eq rfl)
  | ltU => binary_step type_i32 => (.ltU rfl)
  | gtU => binary_step type_i32 => (.gtU rfl)
  | leU => binary_step type_i32 => (.leU rfl)
  | geU => binary_step type_i32 => (.geU rfl)
  | add => binary_step type_i32 => .add
  | and => binary_step type_i32 => (by rw [UInt32.and_comm]; exact .and)
  | eqI64 => binary_step type_i64 => (.eqI64 rfl)
  | f64Eq =>
    exact binaryFloat type_f64 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f64Eq a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Lt =>
    exact binaryFloat type_f64 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f64Lt a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Le =>
    exact binaryFloat type_f64 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f64Le a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Eq =>
    exact binaryFloat type_f32 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f32Eq a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Lt =>
    exact binaryFloat type_f32 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f32Lt a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Le =>
    exact binaryFloat type_f32 (res := .i32) (v := .i32) (fun _ => trivial)
      (fun a b => if f32Le a b then 1 else 0)
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | neI64 => binary_step type_i64 => (.neI64 rfl)
  | ltUI64 => binary_step type_i64 => (.ltUI64 rfl)
  | leUI64 => binary_step type_i64 => (.leUI64 rfl)
  | ltSI64 => binary_step type_i64 => (.ltSI64 rfl)
  | leSI64 => binary_step type_i64 => (.leSI64 rfl)
  | geUI64 => binary_step type_i64 => (.geUI64 rfl)
  | addI64 => binary_step type_i64 => .addI64
  | subI64 => binary_step type_i64 => .subI64
  | mulI64 => binary_step type_i64 => .mulI64
  | divUI64 => exact Checks.divUI64
  | remUI64 => exact Checks.remUI64
  | andI64 => binary_step type_i64 => .andI64
  | orI64 => binary_step type_i64 => .orI64
  | xorI64 => binary_step type_i64 => .xorI64
  | shlI64 => binary_step type_i64 => .shlI64
  | shrUI64 => binary_step type_i64 => .shrUI64
  | shrSI64 => binary_step type_i64 => .shrSI64
  | f32Add =>
    exact binaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial)
      f32Add
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Sub =>
    exact binaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial)
      f32Sub
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Mul =>
    exact binaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial)
      f32Mul
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f32Div =>
    exact binaryFloat type_f32 (res := .f32) (v := .f32) (fun _ => trivial)
      f32Div
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Add =>
    exact binaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial)
      f64Add
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Sub =>
    exact binaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial)
      f64Sub
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Mul =>
    exact binaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial)
      f64Mul
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)
  | f64Div =>
    exact binaryFloat type_f64 (res := .f64) (v := .f64) (fun _ => trivial)
      f64Div
      (by intros; rw [execOne.eq_def]) rfl (fun _ => rfl) (fun _ _ => rfl)

#print axioms Checks.binary

end LeanExe.X86.Execution.Fuel
