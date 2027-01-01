module

public import LeanExe.Encoding.Grouped
public import LeanExe.Encoding.SizeBound
public import LeanExe.Encoding.FormCheck

@[expose] public section

namespace Wasm.Encoding.Grouped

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

private theorem prepend_run (t : ValueType) (gs : List (Nat × ValueType)) (n : Nat) :
    (List.replicate (n + 1) t).foldr prepend gs =
      match gs with
      | [] => [(n + 1, t)]
      | (m, u) :: rest =>
        if t = u then (m + (n + 1), t) :: rest else (n + 1, t) :: (m, u) :: rest := by
  induction n with
  | zero => cases gs <;> simp [prepend]
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    cases gs with
    | nil => simp [prepend]
    | cons pair rest =>
      rcases pair with ⟨m, u⟩
      by_cases h : t = u <;> simp [prepend, h, Nat.add_assoc]

private theorem run_bound (t : ValueType) (ts : List ValueType) (n : Nat) :
    let gs := groups (List.replicate n t ++ ts)
    gs.length ≤ (groups ts).length + 1 ∧
    (gs.map entrySize).sum ≤ Size.u32 n + 1 + ((groups ts).map entrySize).sum := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [groups, List.foldr_append, prepend_run]
    cases ts.foldr prepend [] with
    | nil => simp [entrySize]
    | cons pair rest =>
      rcases pair with ⟨m, u⟩
      have := Size.u32_add m (n + 1)
      by_cases h : t = u <;> simp [h, entrySize] <;> omega

private theorem items_bound {bytes : Spec.Bytes} {gs : List (Nat × ValueType)}
    (h : Spec.Items Spec.LocalGroup bytes gs) :
    let ts := gs.flatMap (fun (n, t) => List.replicate n t)
    (groups ts).length ≤ gs.length ∧ ((groups ts).map entrySize).sum ≤ bytes.length ∧
    ∀ t ∈ ts, ValueForm t := by
  induction h with
  | nil => simp [groups]
  | cons _ _ _ tail head _ ih =>
    cases head with
    | intro _ typeBytes n t count type =>
      have hw := Size.u32_le count
      have ht : typeBytes.length = 1 := by cases type <;> rfl
      obtain ⟨len, sum⟩ := run_bound t (tail.flatMap (fun (m, u) => List.replicate m u)) n
      obtain ⟨l, s, supported⟩ := ih
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at len sum l s ⊢
      refine ⟨by omega, by omega, ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact (List.mem_replicate.mp h).2.symm ▸ type.form
      · exact supported _ h

private theorem entry_produces (ts : List ValueType) (count : ts.length < 2 ^ 32)
    (supported : ∀ t ∈ ts, ValueForm t) : ∀ g ∈ groups ts, Produces (entry g) (entrySize g) := by
  rintro ⟨n, t⟩ hg
  have pos : 0 < n := positive ts _ hg
  obtain ⟨_, _, split⟩ := List.mem_iff_append.mp hg
  have expanded := expand_groups ts
  rw [split, List.flatMap_append, List.flatMap_cons] at expanded
  have total := congrArg List.length expanded
  simp only [List.length_append, List.length_replicate] at total
  have ht : t ∈ ts := by
    rw [← expanded]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
  obtain ⟨x, hx, lx⟩ := u32_produces n (by omega)
  obtain ⟨y, hy, ly⟩ := valueType_produces t (supported _ ht)
  simp only [Produces, entry, hx, hy]
  exact ⟨_, rfl, by simp [lx, ly, entrySize]⟩

/-- Among all vectors expanding to the same ordered types, including padded counts
and zero-length groups, the grouped writer emits one of minimum byte length. -/
theorem locals_minimal {ts : List ValueType} {bytes : Spec.Bytes} (h : Spec.GroupedLocals bytes ts) :
    ∃ out, locals ts = .ok out ∧ out.val.length ≤ bytes.length := by
  obtain ⟨count, _, vec, same⟩ := h
  cases vec with
  | intro _ _ _ size items =>
    have h := items_bound items
    rw [same] at h
    obtain ⟨len, sum, supported⟩ := h
    obtain ⟨out, ho, written⟩ := vector_produces entry entrySize (groups ts)
      (Nat.lt_of_le_of_lt len (Decoder.unsigned_lt size)) (entry_produces ts count supported)
    simp only [locals, count, dite_true, ho]
    refine ⟨_, rfl, ?_⟩
    change out.val.length ≤ _
    rw [written, Size.vector, List.length_map, List.length_append]
    exact Nat.add_le_add (Nat.le_trans (Size.u32_mono len) (Size.u32_le size)) sum

theorem of_canonical {ts : List ValueType} {bytes : Spec.Bytes} (h : Spec.Vector Spec.Local bytes ts) :
    Spec.GroupedLocals bytes ts := by
  refine ⟨Decoder.vector_length_lt h, ts.map (fun t => (1, t)), ?_, Decoder.ones_flatMap ts⟩
  cases h with
  | intro _ _ ts count items =>
    refine .intro _ _ _ (by simpa only [List.length_map] using count) ?_
    clear count
    induction items with
    | nil => exact .nil
    | cons _ _ _ _ head _ ih =>
      cases head with
      | intro _ _ type =>
        exact .cons _ _ _ _ (.intro [1] _ 1 _
          (.terminal 32 1 (by decide) (by decide) (by decide)) type) ih

theorem locals_le (ts : List ValueType) : NoLarger (locals ts) (vector localEntry ts) :=
  fun old _ => locals_minimal (of_canonical old.property)

theorem locals_size (ts : List ValueType) (count : ts.length < 2 ^ 32)
    (supported : ∀ t ∈ ts, ValueForm t) :
    ∃ out, locals ts = .ok out ∧ out.val.length ≤ Size.u32 ts.length + 2 * ts.length := by
  obtain ⟨old, ho, len⟩ := vector_produces localEntry (fun _ => 2) ts count
    (fun t mem => localEntry_produces t (supported t mem))
  rw [Size.vector, List.length_map, sum_const] at len
  rw [← len]
  exact locals_le ts old ho

theorem encode_minimal {other : LocalFormat}
    (grammar : ∀ {bytes ts}, other.decls bytes ts → Spec.GroupedLocals bytes ts)
    {m : Wasm.Module} {original : ByteArray} (success : other.encode m = .ok original) :
    ∃ out, encode m = .ok out ∧ out.size ≤ original.size :=
  LocalFormat.encode_size (a := format) (b := other)
    (fun _ old _ => locals_minimal (grammar old.property)) success

theorem encode_size {m : Wasm.Module} {original : ByteArray}
    (success : Encoding.encode m = .ok original) :
    ∃ out, encode m = .ok out ∧ out.size ≤ original.size :=
  encode_minimal (other := canonical) of_canonical success

theorem encode_complete (m : Wasm.Module) (ready : Ready m) :
    ∃ bytes, encode m = .ok bytes ∧ Spec.ModuleBytesFor Spec.GroupedLocals bytes.data.toList m := by
  obtain ⟨_, canon, _⟩ := Encoding.encode_complete m ready
  obtain ⟨bytes, ok, _⟩ := encode_size canon
  exact ⟨bytes, ok, encode_correct m bytes ok⟩

end Wasm.Encoding.Grouped
