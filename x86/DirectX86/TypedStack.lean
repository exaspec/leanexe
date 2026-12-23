module

public import DirectX86.ControlWiden

/-! Relate a typed Wasm stack to an array of native words. Incoming words
may have arbitrary upper halves. A narrow value on the operand stack
always has a zero high half, including the returned result. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def scalar : ValueType → Bool
  | .i32 | .i64 | .f32 | .f64 => true
  | _ => false

def decode (t : ValueType) (w : UInt64) : Value :=
  match t with
  | .i32 => .i32 (low32 w)
  | .f32 => .f32 (low32 w)
  | .f64 => .f64 w
  | _ => .i64 w

def bits : Value → UInt64
  | .i32 x | .f32 x => x.toUInt64
  | .i64 x | .f64 x => x
  | _ => 0

inductive Encodes : ValueType → UInt64 → Value → Prop
  | i32 (x : UInt32) : Encodes .i32 x.toUInt64 (.i32 x)
  | i64 (x : UInt64) : Encodes .i64 x (.i64 x)
  | f32 (x : UInt32) : Encodes .f32 x.toUInt64 (.f32 x)
  | f64 (x : UInt64) : Encodes .f64 x (.f64 x)

variable {ws us : Words} {k n i j off mid last : Nat} {t : ValueType} {x : UInt64}
    {ps ts ds : List ValueType} {vs : List Value} {v : Value} {text : List Byte}

theorem Encodes.word (ok : Encodes t x v) : bits v = x := by cases ok <;> rfl

theorem Encodes.read (ok : Encodes t x v) : decode t x = v := by
  cases ok <;> simp [decode, low32]

inductive Fits (ws : Words) (k : Nat) : List ValueType → List Value → Prop
  | nil : Fits ws k [] []
  | cons {t : ValueType} {ts : List ValueType} {v : Value} {vs : List Value} (top : Encodes t (ws (k+ts.length)) v) (tail : Fits ws k ts vs) :
      Fits ws k (t :: ts) (v :: vs)

theorem Fits.keep (ok : Fits ws k ts vs) (outside : i < k ∨ k+ts.length ≤ i) :
    Fits (put ws i x) k ts vs := by
  induction ok with
  | nil => exact .nil
  | @cons t ts v vs top tail ih =>
    simp only [List.length_cons] at outside
    refine .cons ?_ (ih (by omega))
    simpa only [put, ite_eq_right (show k+ts.length ≠ i by omega)] using top

theorem Fits.push (ok : Fits ws k ts vs) (value : Encodes t x v) :
    Fits (put ws (k+ts.length) x) k (t :: ts) (v :: vs) := by
  refine .cons ?_ (ok.keep (.inr (Nat.le_refl _)))
  simpa [put] using value

def params (ps : List ValueType) (ws : Words) : List Value :=
  (List.range ps.length).map fun i => decode (ps[i]?.getD .i64) (ws i)

@[simp] theorem params_length : (params ps ws).length = ps.length := by simp [params]

theorem params_get (atI : ps[i]? = some t) : (params ps ws)[i]? = some (decode t (ws i)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
  simp [params, lt, eq]

theorem params_keep (above : ps.length ≤ i) : params ps (put ws i x) = params ps ws := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  simp [put, show j ≠ i by omega]

theorem params_placed (ps : List ValueType) (ws args : Words) :
    params ps (Copy.placed ws args ps.length) = params ps args := by
  apply List.map_congr_left
  intro i hi
  simp [Copy.placed, List.mem_range.mp hi]

theorem params_set (atI : ps[i]? = some t) (value : Encodes t x v) :
    (params ps ws).set i v = params ps (put ws i x) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    by_cases eq : j = i
    · subst j
      simp [params, put, atI, value.read]
    · simp [params, put, eq, Ne.symm eq]

#print axioms Fits.push
#print axioms params_set

end LeanExe.X86.Native.Typed
