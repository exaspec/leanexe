module

public import LeanExe.Optimization.Walk

@[expose] public section

namespace LeanExe.Optimization.Shorten

open Wasm

theorem zeroTest (tail : Program) :
    SameCode (.constI64 0 :: .eqI64 :: tail) (.eqzI64 :: tail) := by
  intro fuel m σ st s env
  cases fuel with
  | zero =>
    apply Or.inl
    simp only [exec, execOne.eq_def]
  | succ _ =>
    cases hs : s.values with
    | nil =>
      simp only [exec, execOne.eq_def, hs]
      exact .inr ⟨_, _, rfl, rfl⟩
    | cons v vs =>
      cases v <;> simp only [exec, execOne.eq_def, hs] <;>
        first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

theorem narrowTest (tail : Program) :
    SameCode (.extendUI32 :: .eqzI64 :: tail) (.eqz :: tail) := by
  intro fuel m σ st s env
  cases fuel with
  | zero =>
    apply Or.inl
    simp only [exec, execOne.eq_def]
  | succ _ =>
    have widen (v : UInt32) : UInt64.ofNat v.toNat = 0 ↔ v = 0 := by
      rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt64.toNat_ofNat_of_lt' (by change v.toNat < 2^64; have := v.toNat_lt; omega)]
      rfl
    cases hs : s.values with
    | nil =>
      simp only [exec, execOne.eq_def, hs]
      exact .inr ⟨_, _, rfl, rfl⟩
    | cons v vs =>
      cases v <;> simp only [exec, execOne.eq_def, hs, widen] <;>
        first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

/-- Both rewrites leave an i32 flag. The right-to-left walk can apply
them consecutively when the compiler tests a widened flag against zero. -/
def tests : Rule
  | .constI64 a, .eqI64 :: tail =>
    if h : a = 0 then ⟨.eqzI64 :: tail, by subst a; exact zeroTest tail⟩
    else ⟨_, SameCode.refl _⟩
  | .extendUI32, .eqzI64 :: tail => ⟨.eqz :: tail, narrowTest tail⟩
  | _, _ => ⟨_, SameCode.refl _⟩

/-- The premise checks the effective shift. It covers the top bit and
prevents rewriting a zero multiplier to a shift by zero. -/
theorem scale (a k : UInt64) (h : a.toNat = 2 ^ (k.toNat % 64)) (tail : Program) :
    SameCode (.constI64 a :: .mulI64 :: tail) (.constI64 k :: .shlI64 :: tail) := by
  have mul (x : UInt64) : x * a = x <<< (k % 64) := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, h]
    simp
  intro fuel m σ st s env
  cases fuel with
  | zero =>
    apply Or.inl
    simp only [exec, execOne.eq_def]
  | succ _ =>
    cases hs : s.values with
    | nil =>
      simp only [exec, execOne.eq_def, hs]
      exact .inr ⟨_, _, rfl, rfl⟩
    | cons v vs =>
      cases v <;> simp only [exec, execOne.eq_def, hs, mul] <;>
        first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

def powers : Rule
  | .constI64 a, .mulI64 :: tail =>
    let k := a.toNat.log2.toUInt64
    if h : a.toNat = 2 ^ (k.toNat % 64) then
      ⟨.constI64 k :: .shlI64 :: tail, scale a k h tail⟩
    else ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

end LeanExe.Optimization.Shorten
