module

public import DirectX86.PackedText
public import DirectX86.DecodeNative

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

theorem placed_size (code : ByteArray) (p n : Nat) (room : p+4 ≤ code.size) :
    (put32 code p n).size = code.size := by
  have same := congrArg PackedText.size (PackedText.pack_put32 code p n room)
  exact same

theorem placed_other (code : ByteArray) (p n i : Nat) (room : p+4 ≤ code.size)
    (apart : i < p ∨ p+4 ≤ i) : (put32 code p n).data[i]? = code.data[i]? := by
  have le : p ≤ code.data.toList.length := by simpa using Nat.le_of_add_right_le room
  have len : (word n).length = 4 := by simp [word, Native.le]
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, PackedText.placed _ _ _ room]
  have left := List.length_take_of_le le
  cases apart with
  | inl lt => rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
  | inr after =>
    rw [List.getElem?_append_right (by omega), left, List.getElem?_append_right (by omega),
      len, List.getElem?_drop, show p+4+(i-p-4) = i by omega]

def Unlinked (xs : List (Nat × Label)) (i : Nat) : Prop :=
  ∀ p l, (p,l) ∈ xs → i < p ∨ p+4 ≤ i

private theorem across {xs : List (Nat × Label)} {i : Nat} {a b : ByteArray}
    {g : Nat × Label → ByteArray → Except String (ForInStep ByteArray)}
    (write : ∀ p l c step, g (p,l) c = .ok step →
      ∃ n, p+4 ≤ c.size ∧ step = .yield (put32 c p n))
    (h : forIn xs a g = .ok b) (safe : Unlinked xs i) :
    b.size = a.size ∧ b.data[i]? = a.data[i]? := by
  induction xs generalizing a with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    exact ⟨rfl,rfl⟩
  | cons item rest ih =>
    obtain ⟨p,l⟩ := item
    rw [List.forIn_cons] at h
    cases run : g (p,l) a with
    | error => rw [run] at h; contradiction
    | ok step =>
      obtain ⟨n, room, rfl⟩ := write p l a step run
      rw [run] at h
      obtain ⟨size, keep⟩ := ih (a := put32 a p n) h
        (fun _ _ mem => safe _ _ (List.mem_cons_of_mem _ mem))
      exact ⟨size.trans (placed_size _ _ _ room),
        keep.trans (placed_other _ _ _ _ room (safe p l List.mem_cons_self))⟩

theorem link_keep {s : Builder} {code : ByteArray} (h : link s = .ok code)
    {i : Nat} (safe : Unlinked s.links.toList i) :
    code.size = s.code.size ∧ code.data[i]? = s.code.data[i]? := by
  simp only [link, ← Array.forIn_toList, bind_pure] at h
  refine across ?_ h safe
  intro p l c step ok
  dsimp only at ok
  repeat' first | contradiction | split at ok
  rename_i room _
  cases ok
  exact ⟨_, of_decide_eq_true (Bool.and_eq_true_iff.mp room).1, rfl⟩

#print axioms link_keep

end LeanExe.X86.Native.Interval
