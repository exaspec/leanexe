module

public import DirectX86.FlowCall

/-! Represent the parameter file and the live operand stack by one
vector. A write outside either interval preserves that interval. -/

@[expose] public section

namespace LeanExe.X86.Slot.Linear

def values (k : Nat) (ws : Words) : Nat → List Wasm.Value
  | 0 => []
  | h+1 => .i64 (ws (k+h)) :: values k ws h

def point (k h : Nat) (ws : Words) : Point :=
  ⟨List.replicate h .i64, values k ws h, ws⟩

variable {m : Wasm.Module} {k n h i j : Nat} {ws : Words} {x : UInt64}

theorem values_put (out : i < k ∨ k+h ≤ i) :
    values k (put ws i x) h = values k ws h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [values, values, ih (by omega)]
    simp [put, show k+h ≠ i by omega]

theorem arguments_put :
    (arguments k ws).set i (.i64 x) = arguments k (put ws i x) := by
  apply List.ext_getElem
  · simp [arguments]
  · intro j hj hj'
    by_cases eq : j = i
    · subst j
      simp [arguments, put]
    · simp [arguments, eq, Ne.symm eq, put]

theorem arguments_keep (le : k ≤ i) :
    arguments k (put ws i x) = arguments k ws := by
  apply List.map_congr_left
  intro j mem
  have := List.mem_range.mp mem
  simp [put, show j ≠ i by omega]

theorem push (k h : Nat) (ws : Words) (x : UInt64) :
    (point k h ws).push (k+h) x = point k (h+1) (put ws (k+h) x) := by
  simp only [point, Point.push, List.replicate_succ, values, values_put (Or.inr (Nat.le_refl _))]
  simp [put]

theorem written (tee : Bool) (lt : i < k) :
    (point k h ws).written (k+h) i tee =
      point k (if tee then h+1 else h) (put ws i (ws (k+h))) := by
  cases tee <;> simp only [Point.written, Bool.false_eq_true, ↓reduceIte,
    Point.top, point, values_put (Or.inl lt), List.replicate_succ, values]

def Advances (m : Wasm.Module) (k n h j : Nat) (p : Wasm.Program)
    (bytes : List UInt8) (peak steps : Nat) : Prop :=
  ∀ ws, ∃ us, Flow (callee m k n ws) (point k h ws) (point k j us)
    (arguments k us) [] p bytes peak steps

theorem idle (m : Wasm.Module) (k n h : Nat) :
    Advances m k n h h [] [] 0 0 := by
  intro ws
  refine ⟨ws, ?_, ?_, ?_, ?_⟩
  · simp
  · intro b rest
    simp [extend]
  · intros
    rfl
  · intro X start sp a v pre post body init
    exact ⟨init, fun _ _ _ => rfl, Outside.refl⟩

#print axioms values_put
#print axioms arguments_put
#print axioms arguments_keep
#print axioms push
#print axioms written
#print axioms idle

end LeanExe.X86.Slot.Linear
