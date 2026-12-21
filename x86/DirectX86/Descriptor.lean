module

public import DirectX86.ElfText

/-! The descriptor writer includes each function entry as an eight-byte
word. Compare successful runs at the first possible difference, before
any variable-length suffix is processed. -/

@[expose] public section

namespace LeanExe.X86.Native.Object

private abbrev Parts := List ByteArray
private def bytes (ps : Parts) := (pack ps.reverse).data.toList

private theorem cons_bytes (p : ByteArray) (ps : Parts) :
    bytes (p :: ps) = bytes ps ++ p.data.toList := by
  simp [bytes, pack_contents]

theorem unbind {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem extends_parts {α β : Type} (get : β → Parts)
    {xs : List α} {initial final : β}
    {step : α → β → Except String (ForInStep β)}
    (run : forIn xs initial step = .ok final)
    (more : ∀ x b s, step x b = .ok s →
      ∃ p next, s = .yield next ∧ get next = p :: get b) :
    bytes (get initial) <+: bytes (get final) := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil] at run
    have eq : initial = final := Except.ok.inj run
    rw [eq]
    exact List.prefix_rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨s, hit, rest⟩ := unbind run
    obtain ⟨p, next, rfl, pushed⟩ := more x initial s hit
    have pre := ih (initial := next) rest
    rw [pushed, cons_bytes] at pre
    exact (List.prefix_append _ _).trans pre

private def record (m : Wasm.Module) (es : Array Nat) (i : Nat) (ps : Parts) :
    Except String (ForInStep Parts) := do
  let (args, results) ← signature m i
  let some e := es[i]? | throw s!"missing function {i}"
  let r := longs [e, args.length, results.length] ++ (← (args ++ results).mapM tag)
  return .yield (pad (block r) :: ps)

private theorem suffix {m : Wasm.Module} {es : Array Nat} {xs : List Nat} {ps out : Parts}
    (h : forIn xs ps (record m es) = .ok out) :
    bytes ps <+: bytes out := by
  apply extends_parts id h
  intro i b s step
  unfold record at step
  obtain ⟨⟨args, results⟩, _, rest⟩ := unbind step
  cases found : es[i]? with
  | none => simp [found] at rest
  | some e =>
    simp only [found] at rest
    obtain ⟨ts, _, done⟩ := unbind rest
    cases Except.ok.inj done
    exact ⟨_, _, rfl, rfl⟩

theorem success_left {α : Type} {x y : Except String α} {p : Prop} [Decidable p] {a : α}
    (h : (if p then x else y) = .ok a) (bad : y ≠ .ok a) : x = .ok a := by
  split at h <;> first | exact h | contradiction

theorem success_right {α : Type} {x y : Except String α} {p : Prop} [Decidable p] {a : α}
    (h : (if p then x else y) = .ok a) (bad : x ≠ .ok a) : y = .ok a := by
  split at h <;> first | exact h | contradiction

set_option maxHeartbeats 700000 in
private theorem begin_records {m : Wasm.Module} {a b : Image} {info : ByteArray}
    (l : describe m a = .ok info) (r : describe m b = .ok info) :
    ∃ pre left right,
      forIn (List.range (m.funcs.length + m.imports.length)) pre (record m a.entries) = .ok left ∧
      forIn (List.range (m.funcs.length + m.imports.length)) pre (record m b.entries) = .ok right ∧
      bytes left <+: info.data.toList ∧ bytes right <+: info.data.toList := by
  unfold describe at l r
  by_cases guard : (m.startFunc.isSome || !m.extraMemories.isEmpty || !m.elements.isEmpty) = true
  · rw [ite_eq_left guard] at l; contradiction
  rw [ite_eq_right guard] at l r
  let mem := m.memory.getD {pagesMin := 0, pagesMax := some 0}
  let cap := (mem.pagesMax.getD 65536).toNat
  by_cases limit : (mem.is64 || decide (cap > 65536) || decide (mem.pagesMin.toNat > cap)) = true
  · rw [ite_eq_left limit] at l; contradiction
  rw [ite_eq_right limit] at l r
  obtain ⟨globals, g, l⟩ := unbind l
  obtain ⟨globals₂, gr, r⟩ := unbind r
  have ge := Except.ok.inj (gr.symm.trans g)
  subst globals₂
  obtain ⟨first, data, l⟩ := unbind l
  obtain ⟨first₂, dr, r⟩ := unbind r
  have de := Except.ok.inj (dr.symm.trans data)
  subst first₂
  obtain ⟨left, lrun, l⟩ := unbind l
  obtain ⟨right, rrun, r⟩ := unbind r
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range'] at lrun rrun
  refine ⟨first, left, right, lrun, rrun, ?_, ?_⟩

  rotate_left
  have run := r
  rotate_left
  have run := l
  all_goals
    obtain ⟨imports, irun, finish⟩ := unbind run
    obtain ⟨exports, erun, last⟩ := unbind finish
    have h : pack exports.1.reverse = info := Except.ok.inj last
    rw [← h]
    apply (extends_parts id irun ?_).trans
    · apply extends_parts Prod.fst erun
      rintro ⟨name, kind, i⟩ ⟨parts, names⟩ s step
      dsimp only at step
      have valid := success_left step (by intro h; contradiction)
      have fresh := success_right valid (by intro h; contradiction)
      split at fresh
      · split at fresh
        · obtain ⟨_, _, typed⟩ := unbind fresh
          obtain ⟨_, _, done⟩ := unbind typed
          cases Except.ok.inj done
          exact ⟨_, _, rfl, rfl⟩
        · contradiction
      · cases Except.ok.inj fresh
        exact ⟨_, _, rfl, rfl⟩
    · intro x ps s step
      cases Except.ok.inj step
      exact ⟨_, _, rfl, rfl⟩

theorem append_contents (b : ByteArray) (xs : List UInt8) :
    (append b xs).data.toList = b.data.toList ++ xs := by
  unfold append
  induction xs generalizing b with
  | nil => simp
  | cons v vs ih => simp [ih, ByteArray.data_push]

private theorem head_word {m : Wasm.Module} {es : Array Nat} {i : Nat} {ps : Parts}
    {s : ForInStep Parts} (h : record m es i ps = .ok s) :
    ∃ v rest, es[i]? = some v ∧ s = .yield rest ∧
      (bytes ps ++ q v) <+: bytes rest := by
  unfold record at h
  obtain ⟨⟨_, _⟩, _, step⟩ := unbind h
  cases eq : es[i]? with
  | none => simp [eq] at step
  | some v =>
    simp only [eq] at step
    obtain ⟨ts, _, done⟩ := unbind step
    cases Except.ok.inj done
    refine ⟨v, _, rfl, rfl, ?_⟩
    rw [cons_bytes, pad, append_contents]
    simp only [longs, List.flatMap_cons, block, List.append_assoc]
    rw [← List.append_assoc]
    exact List.prefix_append _ _

/-- All function offsets fit in one descriptor word. -/
def Fits (es : Array Nat) : Prop := ∀ v ∈ es, v < 256^8

theorem compiled_entries {m : Wasm.Module} {im : Image} {depth : Nat}
    (h : compile m depth = .ok im) : ∀ v ∈ im.entries, v < im.code.size := by
  obtain ⟨_, _, _, _, _, starts⟩ := compile_control h
  intro v mem
  obtain ⟨pre, chunk, tail, _, eq, plen, _, live, _⟩ := starts v mem
  have len := congrArg List.length eq
  simp only [List.length_map, List.length_append, Array.length_toList, plen] at len
  have pos : 0 < chunk.length := List.length_pos_iff.mpr live
  change im.code.size = v + _ at len
  omega

private theorem records_eq {m : Wasm.Module} {a b : Array Nat} {info : List UInt8}
    (small : Fits a) (other : Fits b) {xs : List Nat} {ps left right : Parts}
    (l : forIn xs ps (record m a) = .ok left) (r : forIn xs ps (record m b) = .ok right)
    (lp : bytes left <+: info) (rp : bytes right <+: info) :
    ∀ j ∈ xs, a[j]? = b[j]? := by
  induction xs generalizing ps with
  | nil => simp
  | cons i is ih =>
    rw [List.forIn_cons] at l r
    obtain ⟨s, ls, remL⟩ := unbind l
    obtain ⟨t, rs, remR⟩ := unbind r
    obtain ⟨x, p, ax, rfl, hx⟩ := head_word ls
    obtain ⟨y, q', by', rfl, hy⟩ := head_word rs
    change forIn is p (record m a) = .ok left at remL
    change forIn is q' (record m b) = .ok right at remR
    obtain ⟨tail₁, e₁⟩ := hx.trans ((suffix remL).trans lp)
    obtain ⟨tail₂, e₂⟩ := hy.trans ((suffix remR).trans rp)
    rw [← e₂, List.append_assoc, List.append_assoc] at e₁
    have fields := List.append_inj_left (List.append_cancel_left e₁) (by simp [q, le])
    have same : x = y := le_injective (small x (Array.mem_iff_getElem?.mpr ⟨i, ax⟩))
      (other y (Array.mem_iff_getElem?.mpr ⟨i, by'⟩)) fields
    subst y
    have eq : record m a i ps = record m b i ps := by unfold record; rw [ax, by']
    rw [eq, rs] at ls
    cases ls
    intro j member
    rcases List.mem_cons.mp member with rfl | later
    · exact ax.trans by'.symm
    · exact ih remL remR j later

theorem describe_entries {m : Wasm.Module} {a b : Image} {info : ByteArray}
    (l : describe m a = .ok info) (r : describe m b = .ok info)
    (alen : a.entries.size = m.imports.length + m.funcs.length)
    (blen : b.entries.size = m.imports.length + m.funcs.length)
    (small : Fits a.entries) (other : Fits b.entries) :
    a.entries = b.entries := by
  obtain ⟨_, _, _, first, second, lp, rp⟩ := begin_records l r
  apply Array.ext (alen.trans blen.symm)
  intro i lt _
  have eq := records_eq small other first second lp rp i (List.mem_range.mpr (by omega))
  simpa [Array.getElem?_eq_getElem, lt, show i < b.entries.size by omega] using eq

#print axioms describe_entries

end LeanExe.X86.Native.Object
