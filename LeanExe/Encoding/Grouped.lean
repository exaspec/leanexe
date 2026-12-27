module

public import LeanExe.Encoding.Modules
public import LeanExe.Encoding.DecodeCorrect.Types

@[expose] public section

namespace Wasm.Encoding.Spec

inductive LocalGroup : Bytes → Nat × Wasm.ValueType → Prop
  | intro (countBytes typeBytes : Bytes) (n : Nat) (t : Wasm.ValueType)
      (count : Unsigned 32 countBytes n) (type : ValType typeBytes t) :
      LocalGroup (countBytes ++ typeBytes) (n, t)

def GroupedLocals (bytes : Bytes) (types : List Wasm.ValueType) : Prop :=
  ∃ groups, Vector LocalGroup bytes groups ∧
    groups.flatMap (fun (n, t) => List.replicate n t) = types

end Wasm.Encoding.Spec

namespace Wasm.Encoding.Grouped

def prepend (t : ValueType) : List (Nat × ValueType) → List (Nat × ValueType)
  | [] => [(1, t)]
  | (n, u) :: rest => if t = u then (n + 1, t) :: rest else (1, t) :: (n, u) :: rest

def groups (types : List ValueType) : List (Nat × ValueType) :=
  types.foldr prepend []

theorem expand_groups (types : List ValueType) :
    (groups types).flatMap (fun (n, t) => List.replicate n t) = types := by
  induction types with
  | nil => rfl
  | cons t ts ih =>
    change (prepend t (groups ts)).flatMap _ = t :: ts
    cases h : groups ts with
    | nil => rw [h] at ih; exact congrArg (t :: ·) ih
    | cons pair rest =>
      rcases pair with ⟨n, u⟩
      rw [h] at ih
      by_cases eq : t = u
      · subst u
        rw [prepend, ite_eq_left rfl]
        exact congrArg (t :: ·) ih
      · rw [prepend, ite_eq_right eq]
        exact congrArg (t :: ·) ih

def entry (g : Nat × ValueType) : Result Spec.LocalGroup g := do
  let count ← u32 g.1
  let type ← valueType g.2
  pure ⟨count.val ++ type.val, .intro _ _ _ _ count.property type.property⟩

def locals (types : List ValueType) : Result Spec.GroupedLocals types := do
  let encoded ← vector entry (groups types)
  pure ⟨encoded.val, groups types, encoded.property, expand_groups types⟩

open Decoder in
theorem parses_entry {bytes : Spec.Bytes} {g : Nat × ValueType} (h : Spec.LocalGroup bytes g) :
    Parses localGroup bytes g := by
  match h with
  | .intro _ _ _ _ count type =>
    unfold localGroup
    exact Parses.bind (parses_unsigned count 32 (Nat.le_refl _))
      (Parses.bind_nil (parses_valueType type) (Parses.pure' _))

theorem entry_nonempty {bytes : Spec.Bytes} {g : Nat × ValueType} (h : Spec.LocalGroup bytes g) :
    bytes ≠ [] := by
  match h with
  | .intro _ _ _ _ count _ =>
    exact fun eq => Decoder.unsigned_nonempty count (List.append_eq_nil_iff.mp eq).1

open Decoder in
theorem parses_locals {bytes : Spec.Bytes} {types : List ValueType}
    (h : Spec.GroupedLocals bytes types) :
    ∃ gs, Parses (vec localGroup) bytes gs ∧
      gs.flatMap (fun (n, t) => List.replicate n t) = types := by
  obtain ⟨gs, vector, same⟩ := h
  have parsed := parses_vec_map (g := id) (fun _ _ h => parses_entry h)
    (fun _ _ h => entry_nonempty h) vector
  exact ⟨gs, by simpa only [List.map_id] using parsed, same⟩

end Wasm.Encoding.Grouped
