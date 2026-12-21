module

public import DirectX86.ConstantFill
public import DirectX86.CopyIn

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {X : Setting} {sp ptr : U64} {base m : Nat} {r : IntRegs}
  {w : MachineView} {ws arr : Words}

theorem Slice.arg (h : Slice im p (argumentBytes i)) (bound : 8*(i+1) < 2^31) :
    Copy.argOK (text im) p i = true := by
  unfold argumentBytes at h
  rw [List.append_assoc] at h
  obtain ⟨front,back⟩ := h.split
  refine Bool.and_eq_true_iff.mpr ⟨front.matches ?_,back.matches ?_⟩
  · rw [List.map_append,Bytes.word_map (by omega),← asDisp bound]
    exact Bytes.argument _
  · rw [List.map_append,Bytes.word_map (by omega),← asDisp bound]
    exact Bytes.saveA _

theorem placed_step :
    put (Copy.placed ws arr i) i (arr i) = Copy.placed ws arr (i+1) := by
  funext j
  unfold put Copy.placed
  by_cases eq : j = i
  · simp [eq]
  · simp only [ite_eq_right eq, show j < i+1 ↔ j < i by omega]

theorem Slice.arguments (code : Slice im p (argumentsBytes i))
    (bound : 8*i < 2^31) (room : i ≤ n) (length : i ≤ m)
    (src : 0 < i → Cells X base (text im) ptr m arr w)
    (sep : 0 < i → ptr.toNat + 8*m ≤ sp.toNat ∨ sp.toNat + 8*n ≤ ptr.toNat)
    (dst : At X base (text im) sp n ws p r w) (input : r.gpr.get .rsi = ptr) :
    Reaches X (fun b u => At X base (text im) sp n (Copy.placed ws arr i) (p+15*i) b u ∧
      Keeps r b ∧ b.flags.df = r.flags.df ∧ Outside X sp n w u) (2*i) r w := by
  induction i with
  | zero =>
    have eq : Copy.placed ws arr 0 = ws := by funext j; simp [Copy.placed]
    rw [eq,Nat.mul_zero,Nat.add_zero,Reaches]
    exact ⟨dst,fun _ _ _ => rfl,rfl,.refl⟩
  | succ i ih =>
    rw [argumentsBytes] at code
    obtain ⟨earlier,last⟩ := code.split
    rw [Copy.argLength] at last
    rw [show 2*(i+1) = 2 + 2*i by omega,show p+15*(i+1) = p+15*i+15 by omega,← placed_step]
    refine (ih earlier (by omega) (by omega) (by omega) (fun _ => src (by omega))
      (fun _ => sep (by omega))).bind ?_
    rintro a v ⟨atPC,keep,df,outside⟩
    have args := outside.cells (src (by omega)) dst.2.2.before (sep (by omega))
    have si := (keep .rsi (by decide) (by decide)).trans input
    refine (Copy.takeArg (by omega) (by omega) args atPC si (last.arg bound)).mono ?_
    rintro b u ⟨after,rest,df',writes⟩
    exact ⟨after,keep.trans rest,df'.trans df,outside.trans writes⟩

#print axioms Slice.arguments

end LeanExe.X86.Native.Interval
