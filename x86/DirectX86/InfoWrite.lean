module

public import DirectX86.InfoParse
public import DirectX86.Descriptor
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

def written (parts : List ByteArray) := (pack parts.reverse).data.toList

theorem pushed (p : ByteArray) (ps : List ByteArray) :
    written (p :: ps) = written ps ++ p.data.toList := by simp [written, pack_contents]

variable {α β σ : Type} {xs : List α} {ys : List β} {R : α → β → Prop}

theorem rows (get : σ → List ByteArray) (encode : β → Bytes) (R : α → β → Prop)
    {first last : σ} {step : α → σ → Except String (ForInStep σ)}
    (run : forIn xs first step = .ok last)
    (one : ∀ x s y, step x s = .ok y → ∃ r next, ∃ part : ByteArray, y = .yield next ∧
      R x r ∧ get next = part :: get s ∧ part.data.toList = encode r) :
    ∃ ys, List.Forall₂ R xs ys ∧ written (get last) = written (get first) ++ ys.flatMap encode := by
  induction xs generalizing first with
  | nil =>
    rw [List.forIn_nil] at run
    cases Except.ok.inj run
    exact ⟨[], .nil, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y, head, rest⟩ := unbind run
    obtain ⟨r, next, part, rfl, good, cons, out⟩ := one x first y head
    obtain ⟨rs, rel, endEq⟩ := ih (first := next) rest
    refine ⟨r :: rs, .cons good rel, ?_⟩
    rw [endEq, cons, pushed, out, List.append_assoc, List.flatMap_cons]

theorem related {y : β} (all : List.Forall₂ R xs ys) (mem : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction all with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, r⟩ := ih tail
      exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

theorem pad_eq (b : ByteArray) : (pad b).data.toList = padding b.data.toList := by
  rw [pad_contents, padding, Array.length_toList]
  rfl

theorem padding_eq {xs ys : Bytes} (h : xs.length % 8 = 0) :
    padding (xs ++ ys) = xs ++ padding ys := by
  simp only [padding, List.length_append, List.append_assoc, Nat.add_mod xs.length, h,
    Nat.zero_add, Nat.mod_mod]

theorem blob_eq (b d : ByteArray) (align : b.data.toList.length % 8 = 0) :
    (blob b d).data.toList = b.data.toList ++ putBlob d.data.toList := by
  rw [blob, pad_eq, ByteArray.toList_data_append, append_contents, List.append_assoc,
    padding_eq align, padding_eq (by rw [q_length]), putBlob, Array.length_toList]
  rfl

theorem padded (xs : Bytes) : (padding xs).length % 8 = 0 := by
  simp only [padding, List.length_append, List.length_replicate]
  omega

end LeanExe.X86.Native.Object.Info
