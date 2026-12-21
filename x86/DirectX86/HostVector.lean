module

public import DirectX86.MappedWords
public import DirectX86.ResultWords

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot Native.Typed

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

def WordsAt (X : Setting) (v : MachineView) (base n : Nat) :=
  ∀ i, i < n → ∃ u, word X v (base + 8*i) u

theorem WordsAt.available (cells : WordsAt X v base n) :
    Available X v ⟨base, 8*n⟩ := by
  induction n generalizing base with
  | zero => exact ⟨[], rfl, fun _ _ => .nil⟩
  | succ n ih =>
    obtain ⟨u, first⟩ := cells 0 (by omega)
    obtain ⟨bs, size, rest⟩ := ih (base := base+8) (by
      intro j lt
      rw [show base+8+8*j = base+8*(j+1) by omega]
      exact cells _ (by omega))
    refine ⟨u.toBytes ++ bs, ?_, mapped.append first rest⟩
    change bs.length = 8*n at size
    rw [List.length_append, size]
    change 8 + 8*n = 8*(n+1)
    omega

def pack (vs : List Wasm.Value) := vs.map fun val => (bits val).toBitVec

def storeValues (v : MachineView) (ptr : U64) (vs : List Wasm.Value) :=
  putBytes v ptr.toNat ((pack vs).flatMap Bits.toBytes)

theorem WordsAt.store {ptr : U64} (cells : WordsAt X v ptr.toNat n)
    (apart : v.kernel.space.Apart) (low : ptr.toNat + 8*n < 2^47)
    (typedVs : typed vs ts) (fits : vs.length ≤ n) :
    let w := storeValues v ptr vs
    Writes X (Region.contains ⟨ptr.toNat, 8*n⟩) v w ∧
      VectorAt X w ptr vs ∧ WordsAt X w ptr.toNat n := by
  have src : WordsAt X v ptr.toNat vs.length := fun _ hi => cells _ (Nat.lt_of_lt_of_le hi fits)
  obtain ⟨change, set⟩ := src.available.put (ws := pack vs) apart (by simp [pack])
  refine ⟨change.weaken ?_, ⟨by omega, ?_⟩, ?_⟩
  · simp only [Region.contains]
    omega
  · intro j val atV
    have get : (pack vs)[j]? = some (bits val).toBitVec := by
      rw [pack, List.getElem?_map, atV]
      rfl
    exact ⟨_, (typedVs.atValue atV).choose_spec.2.represents, set.words get _ (.inl rfl)⟩
  · intro j lt
    by_cases inside : j < (pack vs).length
    · exact ⟨_, set.words (List.getElem?_eq_getElem inside)⟩
    · obtain ⟨u, held⟩ := cells j lt
      refine ⟨u, change.word held ?_⟩
      simp only [pack, List.length_map] at inside
      intro k atK hit
      simp only [Region.contains] at atK hit
      omega

#print axioms WordsAt.store

end LeanExe.X86.Execution
