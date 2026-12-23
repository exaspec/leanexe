module

public import DirectX86.CallAudit

/-! Function labels occupy the initial segment of the builder's label
array. Relate each recorded function fixup to the entry of that exact
function, even when two source signatures are identical. -/

@[expose] public section

namespace LeanExe.X86.Native

private def collect (b : Builder) (i : Nat) (es : Array Nat) :
    Except String (ForInStep (Array Nat)) :=
  match b.labels[i]? with
  | some (some p) => .ok (.yield (es.push p))
  | _ => .error s!"missing entry {i}"

def EntriesMatch (b : Builder) (entries : Array Nat) : Prop :=
  ∀ i, i < entries.size → ∃ p, b.labels[i]? = some (some p) ∧ entries[i]? = some p

private theorem collect_ok {b : Builder} {es out : Array Nat} {count : Nat}
    (prior : EntriesMatch b es)
    (h : forIn (List.range' es.size count) es (collect b) = .ok out) :
    out.size = es.size + count ∧ EntriesMatch b out := by
  induction count generalizing es with
  | zero =>
    rw [List.range'_zero, List.forIn_nil] at h
    have eq : es = out := Except.ok.inj h
    exact eq ▸ (show es.size = es.size + 0 ∧ EntriesMatch b es from ⟨rfl, prior⟩)
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons] at h
    cases step : b.labels[es.size]? with
    | none => simp [collect, step] at h; contradiction
    | some entry =>
      cases entry with
      | none => simp [collect, step] at h; contradiction
      | some pos =>
        have got : collect b es.size es = .ok (.yield (es.push pos)) := by simp [collect, step]
        rw [got] at h
        have more : EntriesMatch b (es.push pos) := by
          intro i lt
          rw [Array.size_push] at lt
          rw [Array.getElem?_push]
          by_cases last : i = es.size
          · subst i; exact ⟨pos, step, by simp⟩
          · rw [ite_eq_right last]
            exact prior i (by omega)
        have rest : forIn (List.range' (es.push pos).size n) (es.push pos) (collect b) = .ok out := by
          rw [Array.size_push]
          exact h
        obtain ⟨length, table⟩ := ih more rest
        rw [Array.size_push] at length
        exact ⟨by omega, table⟩

theorem entryOffsets_ok {b : Builder} {count : Nat} {entries : Array Nat}
    (h : entryOffsets b count = .ok entries) :
    entries.size = count ∧ EntriesMatch b entries := by
  unfold entryOffsets at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, bind_pure] at h
  have eq : forIn (List.range' 0 count) #[] (collect b) = .ok entries := h
  simpa using collect_ok (b := b) (es := #[]) (count := count) (fun i lt => by simp at lt) eq

/-- No caller-supplied label map. For a fixup to a function, the
encoded displacement lands on the entry of that very function. -/
def IndexedFixups (m : Wasm.Module) (depth : Nat) (im : Image) : Prop :=
  im.entries.size = m.imports.length + m.funcs.length ∧
  ∃ b, (generate m depth).run
      {labels := Array.replicate (m.imports.length + m.funcs.length) none} = .ok ((), b) ∧
    EntriesMatch b im.entries ∧
    ∀ p i, (p, i) ∈ b.links → i < im.entries.size →
      ∃ off, im.entries[i]? = some off ∧ p + 4 ≤ im.code.size ∧
        relativeTarget im.code p = (off : Int) ∧
        Starts (im.code.data.toList.map UInt8.toBitVec) off

theorem compile_entries {m : Wasm.Module} {depth : Nat} {im : Image}
    (h : compile m depth = .ok im) : IndexedFixups m depth im := by
  obtain ⟨b, gen, table, _, fixups, _⟩ := compile_control h
  obtain ⟨len, matches'⟩ := entryOffsets_ok table
  refine ⟨len, b, gen, matches', ?_⟩
  intro p i member lt
  obtain ⟨off, label, entry⟩ := matches' i lt
  obtain ⟨target, known, rest⟩ := fixups p i member
  rw [label] at known
  cases known
  exact ⟨off, entry, rest⟩

private theorem invoke_slots {f : Frame} {index start count : Nat} {b out : Builder}
    (h : (invoke f index start count).run b = .ok ((), out)) :
    8*(start+count-1+1) < 2^31 ∧ 8*(start+1) < 2^31 := by
  unfold invoke slot at h
  by_cases hi : 8*(start+count-1+1) < 2^31
  · by_cases lo : 8*(start+1) < 2^31
    · exact ⟨hi, lo⟩
    · simp [hi, lo] at h
      contradiction
  · simp [hi] at h
    contradiction

private theorem pushes (c : ByteArray) (xs : List UInt8) :
    (xs.foldl ByteArray.push c).size = c.size + xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega

theorem invoke_fixups {f : Frame} {index start count : Nat} {b out : Builder}
    (h : (invoke f index start count).run b = .ok ((), out)) :
    out.links = (b.links.push (b.code.size + 12, index)).push (b.code.size + 20, f.exit) ∧
    out.code.size = b.code.size + 24 ∧ out.labels = b.labels := by
  obtain ⟨hi, lo⟩ := invoke_slots h
  unfold invoke slot at h
  simp only [hi, lo, ite_true] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).2]
  simp only [TextBuffer.append_bytes, TextBuffer.size_bytes, pushes, List.length_append, List.length_cons, List.length_nil,
    word, le, List.length_map, List.length_range, and_self]

/-- The emission and decoder checks meet at the call displacement.
The caller supplies a trace of the invoke, preservation of its links,
and a decoder hit on the final bytes. No target offset is assumed. -/
theorem indexed_call {m : Wasm.Module} {depth : Nat} {im : Image}
    {b before after : Builder} {f : Frame} {index start count : Nat} {marks : Array Bool}
    (compiled : compile m depth = .ok im)
    (gen : (generate m depth).run
      {labels := Array.replicate (m.imports.length + m.funcs.length) none} = .ok ((), b))
    (emit : (invoke f index start count).run before = .ok ((), after))
    (kept : ∀ link ∈ after.links, link ∈ b.links)
    (bound : index < m.imports.length + m.funcs.length)
    (scan : boundaries im.code = .ok marks)
    (hit : marked marks (before.code.size + 11) = true)
    (opcode : im.code.data[before.code.size + 11]? = some 0xe8) :
    ∃ target, im.entries[index]? = some target ∧
      relativeTarget im.code (before.code.size + 12) = (target : Int) ∧
      Starts (im.code.data.toList.map UInt8.toBitVec) target ∧
      Link.checkSite (((im.code.data.toList.drop before.code.size).take 16).map UInt8.toBitVec)
        before.code.size target (readWord im.code (before.code.size+7) / 8) = true ∧
      AfterCall im.code.data.toList im.entries (before.code.size + 11) ∧
      ∃ exit, b.labels[f.exit]? = some (some exit) ∧
        relativeTarget im.code (before.code.size + 20) = (exit : Int) ∧
        Starts (im.code.data.toList.map UInt8.toBitVec) exit := by
  obtain ⟨_, _, _, link⟩ := compile_link compiled
  obtain ⟨marks', scan', _, _, all⟩ := checkedLink_checks link
  rw [scan] at scan'
  cases scan'
  obtain ⟨len, builder, generated, _, targets⟩ := compile_entries compiled
  rw [gen] at generated
  cases generated
  have links := (invoke_fixups emit).1
  have callLink : (before.code.size + 12, index) ∈ b.links := by
    apply kept
    simp [links]
  obtain ⟨target, entry, _, dest, decoded⟩ := targets _ _ callLink (len.symm ▸ bound)
  have lt : before.code.size + 11 < im.code.size := (Array.getElem?_eq_some_iff.mp opcode).choose
  have checked := Array.all_eq_true_iff_forall_mem.mp all _ (Array.mem_range.mpr lt)
  simp only [directOK, hit, opcode, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd, dest,
    Int.toNat_natCast] at checked
  refine ⟨target, entry, dest, decoded, ?_, afterCall scan checked.2, ?_⟩
  · simpa only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left] using checked.1.2
  · obtain ⟨builder, generated, _, _, fixups, _⟩ := compile_control compiled
    rw [gen] at generated
    cases generated
    have exitLink : (before.code.size + 20, f.exit) ∈ b.links := by
      apply kept
      simp [links]
    obtain ⟨exit, found, _, displacement, begins⟩ := fixups _ _ exitLink
    exact ⟨exit, found, displacement, begins⟩

#print axioms entryOffsets_ok
#print axioms compile_entries
#print axioms invoke_fixups
#print axioms indexed_call

end LeanExe.X86.Native
