module

public import DirectX86.ArgumentForm
public import DirectX86.InvokeRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {ws : Words} {x : UInt64} {k : Nat}

theorem Seen.constant (h : Seen v (Native.constant i x) a () b)
    (room : v.slots ≤ n) : Travel v.image n a.code.size b.code.size ws (put ws i x) 2 := by
  unfold Native.constant at h
  obtain ⟨_,_,head,store⟩ := h.split (Stays.raw_t _) (fun _ => Stays.saveA_t _)
  obtain ⟨bytes,after⟩ := head.raw
  obtain ⟨lt,enc,stop⟩ := store.saveA
  rw [after] at enc stop
  rw [stop]
  have mov := bytes.matches (op := movImm .rax x.toBitVec) (by
    rw [List.map_append,Bytes.literal64]
    exact Bytes.literal _)
  intro X base sp r w here
  exact fillDF (arg := .literal x) here trivial (Nat.lt_of_lt_of_le lt room)
    (Bool.and_eq_true_iff.mpr ⟨mov,enc⟩)

def zeroed (ws : Words) (first count : Nat) : Words :=
  fun i => if first ≤ i ∧ i < first+count then 0 else ws i

def initZero (base i : Nat) : Build Unit := Native.constant (base+i) 0

theorem zeroed_step : zeroed (put ws i 0) (i+1) k = zeroed ws i (k+1) := by
  funext j
  unfold zeroed put
  split
  · rw [ite_eq_left (by omega)]
  · split
    · subst j
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]

theorem Seen.zeroes (h : Seen v (consecutive (initZero first) i k) a () b)
    (room : v.slots ≤ n) :
    Travel v.image n a.code.size b.code.size ws (zeroed ws (first+i) k) (2*k) := by
  induction k generalizing i a ws with
  | zero =>
    rw [consecutive_zero] at h
    obtain ⟨_,rfl⟩ := h.pure
    have eq : zeroed ws (first+i) 0 = ws := by
      funext j
      unfold zeroed
      rw [ite_eq_right (by omega)]
    rw [eq,Nat.mul_zero]
    apply Travel.same
  | succ k ih =>
    rw [consecutive_succ] at h
    obtain ⟨_,_,one,rest⟩ := h.split (Stays.constant_t _ _)
      (fun _ => Stays.consecutive_t (emit := initZero first) (fun _ => Stays.constant_t _ _) _ _)
    rw [← zeroed_step,show 2*(k+1) = 2+2*k by omega]
    exact Travel.thenDo (one.constant room) (ih rest)

#print axioms Seen.constant
#print axioms Seen.zeroes

end LeanExe.X86.Native.Interval
