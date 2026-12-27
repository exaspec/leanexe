module

public import LeanExe.Encoding.Grouped
public import LeanExe.Encoding.Completeness.Basic

@[expose] public section

namespace Wasm.Encoding.Grouped

private theorem unsigned_mono (fuel : Nat) {m n : Nat} (h : m ≤ n) :
    (unsignedFuel fuel m).length ≤ (unsignedFuel fuel n).length := by
  induction fuel generalizing m n with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [unsignedFuel]
    split <;> split <;> simp only [List.length_cons, List.length_nil]
    · exact Nat.le_refl _
    · omega
    · omega
    · exact Nat.succ_le_succ (ih (by omega))

theorem u32_mono {m n : Nat} (h : m ≤ n) : Size.u32 m ≤ Size.u32 n :=
  unsigned_mono _ h

private theorem unsigned_le (fuel n : Nat) (pos : 0 < n) :
    (unsignedFuel fuel n).length ≤ n := by
  induction fuel generalizing n with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [unsignedFuel]
    split
    · exact pos
    · have := ih (n / 128) (by omega)
      rw [List.length_cons]
      omega

theorem positive (types : List ValueType) : ∀ g ∈ groups types, 0 < g.1 := by
  induction types with
  | nil => simp [groups]
  | cons t ts ih =>
    change ∀ g ∈ prepend t (groups ts), _
    cases h : groups ts with
    | nil => simp [prepend]
    | cons pair rest =>
      rcases pair with ⟨n, u⟩
      rw [h] at ih
      simp only [List.forall_mem_cons] at ih
      rw [prepend]
      split <;> rw [List.forall_mem_cons]
      · exact ⟨Nat.succ_pos _, ih.2⟩
      · rw [List.forall_mem_cons]
        exact ⟨Nat.succ_pos _, ih⟩

def entrySize (g : Nat × ValueType) := Size.u32 g.1 + 1

private theorem bounds (gs : List (Nat × ValueType)) (pos : ∀ g ∈ gs, 0 < g.1) :
    let ts := gs.flatMap (fun (n, t) => List.replicate n t)
    gs.length ≤ ts.length ∧ (gs.map entrySize).sum ≤ 2 * ts.length ∧
    ∀ g ∈ gs, g.1 ≤ ts.length ∧ g.2 ∈ ts := by
  induction gs with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨n, t⟩
    simp only [List.forall_mem_cons] at pos
    have hn : Size.u32 n ≤ n := unsigned_le _ n pos.1
    obtain ⟨len, sum, mem⟩ := ih pos.2
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
      List.map_cons, List.sum_cons, List.forall_mem_cons, List.mem_append] at len sum mem ⊢
    refine ⟨by omega, ?_, ⟨by omega, .inl ?_⟩, ?_⟩
    · change Size.u32 n + 1 + _ ≤ _
      omega
    · have : 0 < n := pos.1
      simp [List.mem_replicate, Nat.ne_of_gt this]
    · intro g hg
      obtain ⟨h, ht⟩ := mem g hg
      exact ⟨by omega, .inr ht⟩

/-- The vector includes its group count and each group's variable-length count. -/
theorem locals_size (ts : List ValueType) (count : ts.length < 2 ^ 32)
    (numeric : ∀ t ∈ ts, Numeric t) :
    ∃ out, locals ts = .ok out ∧ out.val.length ≤ Size.u32 ts.length + 2 * ts.length := by
  have h := bounds (groups ts) (positive ts)
  rw [expand_groups] at h
  obtain ⟨len, sum, mem⟩ := h
  have accepted : ∀ g ∈ groups ts, Produces (entry g) (entrySize g) := by
    intro g hg
    obtain ⟨n, t⟩ := mem g hg
    obtain ⟨a, ha, la⟩ := u32_produces g.1 (by omega)
    obtain ⟨b, hb, lb⟩ := valueType_produces g.2 (numeric _ t)
    simp only [Produces, entry, ha, hb]
    exact ⟨_, rfl, by simp [la, lb, entrySize]⟩
  obtain ⟨out, ho, size⟩ := vector_produces entry entrySize (groups ts) (by omega) accepted
  simp only [locals, count, dite_true, ho]
  refine ⟨_, rfl, ?_⟩
  change out.val.length ≤ _
  rw [size, Size.vector, List.length_map]
  exact Nat.add_le_add (u32_mono len) sum

end Wasm.Encoding.Grouped
