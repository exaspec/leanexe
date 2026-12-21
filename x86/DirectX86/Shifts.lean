module

public import DirectX86.Travel

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Slot

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst k steps next : Nat} {ws us vs : Words}

def consecutive (emit : Nat → Build Unit) (i n : Nat) : Build Unit :=
  forIn (List.range' i n) () fun j _ => do
    emit j
    return .yield ()

variable {emit : Nat → Build Unit}

theorem Stays.consecutive_t (ok : ∀ j, Stays body (emit j)) (i n : Nat) :
    Stays body (consecutive emit i n) :=
  forList _ _ fun j _ => bind (ok j) fun _ => ret _

theorem consecutive_zero (emit : Nat → Build Unit) (i : Nat) :
    consecutive emit i 0 = pure () := by
  rw [consecutive, List.range'_zero, List.forIn_nil]

theorem consecutive_succ (emit : Nat → Build Unit) (i n : Nat) :
    consecutive emit i (n+1) = (emit i >>= fun _ => consecutive emit (i+1) n) := by
  simp only [consecutive, List.range'_succ, List.forIn_cons, bind_assoc, pure_bind]

theorem Seen.move (h : Seen v (moveSlot dst src) a () b) (room : v.slots ≤ n) :
    ∃ steps, Travel v.image n a.code.size b.code.size ws (put ws dst (ws src)) steps := by
  unfold moveSlot at h
  split at h
  · rename_i same
    have eq := eq_of_beq same
    subst dst
    obtain ⟨_,rfl⟩ := h.pure
    have id : put ws src (ws src) = ws := by
      funext i
      by_cases e : i = src <;> simp [put,e]
    rw [id]
    exact ⟨0, Travel.same⟩
  · obtain ⟨_,_,read,write⟩ := h.split (Stays.loadA_t _) (fun _ => Stays.saveA_t _)
    exact ⟨2,read.copy write room⟩

def moved (ws : Words) (dst src count : Nat) : Words := fun i =>
  if dst ≤ i ∧ i < dst+count then ws (src+(i-dst)) else ws i

theorem moved_step (order : dst ≤ src) :
    moved (put ws dst (ws src)) (dst+1) (src+1) k = moved ws dst src (k+1) := by
  funext i
  unfold moved put
  split
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  · split
    · subst i
      rw [ite_eq_left (by omega)]
      simp
    · rw [ite_eq_right (by omega)]

def shift (dst src : Nat) (j : Nat) := moveSlot (B := ByteArray) (dst+j) (src+j)

theorem Seen.shifts (h : Seen v (consecutive (shift dst src) i k) a () b)
    (order : dst ≤ src) (room : v.slots ≤ n) :
    ∃ steps, Travel v.image n a.code.size b.code.size ws
      (moved ws (dst+i) (src+i) k) steps := by
  induction k generalizing i a ws with
  | zero =>
    rw [consecutive_zero] at h
    obtain ⟨_,rfl⟩ := h.pure
    have eq : moved ws (dst+i) (src+i) 0 = ws := by
      funext j
      unfold moved
      rw [ite_eq_right (by omega)]
    rw [eq]
    exact ⟨0,Travel.same⟩
  | succ k ih =>
    rw [consecutive_succ] at h
    obtain ⟨_,_,one,rest⟩ := h.split (Stays.move_t _ _)
      (fun _ => Stays.consecutive_t (emit := shift dst src) (fun _ => Stays.move_t _ _) _ _)
    obtain ⟨_,first⟩ := one.move (ws := ws) room
    obtain ⟨_,next⟩ := ih (ws := put ws (dst+i) (ws (src+i))) rest
    rw [← moved_step (by omega : dst+i ≤ src+i)]
    exact ⟨_,first.thenDo next⟩

#print axioms Seen.shifts

end LeanExe.X86.Native.Interval
