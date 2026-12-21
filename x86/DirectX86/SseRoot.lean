module

public import DirectX86.SseRound

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def sticky (r : Nat) :=
  let t := Nat.sqrt (4*r)
  if t*t == 4*r then 2*t else 2*t + 1

theorem sticky_cmp (r m : Nat) :
    (sticky r < 2*m ↔ 4*r < m*m) ∧ (2*m < sticky r ↔ m*m < 4*r) := by
  let t := Nat.sqrt (4*r)
  have l : t*t ≤ 4*r := Nat.sqrt_le _
  have u : 4*r < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have a : m < t → m*m < t*t := fun h =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h.le) (Nat.mul_lt_mul_of_pos_left h (by omega))
  have b : t < m → (t+1)*(t+1) ≤ m*m := fun h => Nat.mul_le_mul h h
  change ((if t*t == 4*r then 2*t else 2*t+1) < _ ↔ _) ∧ (_ < (if t*t == 4*r then 2*t else 2*t+1) ↔ _)
  have e : m = t → m*m = t*t := fun h => by rw [h]
  simp only [beq_iff_eq]
  split <;> omega

theorem double_square (m : Nat) : 2*m*(2*m) = 4 * (m*m) :=
  Nat.mul_mul_mul_comm 2 m 2 m

theorem sticky_div (r : Nat) : sticky r / 4 = Nat.sqrt r := by
  have lower := (sticky_cmp r (2*Nat.sqrt r)).1
  have upper := (sticky_cmp r (2*(Nat.sqrt r + 1))).1
  rw [double_square] at lower upper
  have lo := Nat.sqrt_le r
  have hi : r < (r.sqrt+1)*(r.sqrt+1) := Nat.lt_succ_sqrt r
  omega

theorem sticky_remainder (r k : Nat) :
    let l := r.sqrt / 2^k
    let z := (2*l+1)^2 * 2^(2*k)
    let d := 4 * 2^k
    (2*(sticky r % d) < d ↔ 4*r < z) ∧ (d < 2*(sticky r % d) ↔ z < 4*r) := by
  dsimp only
  have c := sticky_cmp r ((2*(r.sqrt / 2^k)+1)*2^k)
  rw [← Nat.pow_two, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2] at c
  have eq := Nat.mod_add_div (sticky r) (4*2^k)
  rw [← Nat.div_div_eq_div_mul,sticky_div,Nat.mul_comm (4*2^k)] at eq
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at c
  rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc] at eq
  omega

theorem round_root (r k : Nat) :
    Wasm.IEEE32.roundSqrtIntegral r k = round (sticky r) (4*2^k) := by
  have h := sticky_remainder r k
  dsimp only at h
  simp [Wasm.IEEE32.roundSqrtIntegral,round,Ieee.roundDiv,← Nat.div_div_eq_div_mul,sticky_div]
  repeat' first | rfl | omega | split

#print axioms round_root
#print axioms sticky_cmp
#print axioms sticky_div

end LeanExe.X86.Execution.SSE
