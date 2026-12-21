module

public import DirectX86.InfoFields

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

set_option maxHeartbeats 1200000 in
theorem describes {m : Wasm.Module} {im : Image} {info : ByteArray}
    (ok : describe m im = .ok info) :
    ∃ c : Contents, Describes m im c ∧ info.data.toList = c.bytes := by
  unfold describe at ok
  by_cases guard : (m.startFunc.isSome || !m.extraMemories.isEmpty || !m.elements.isEmpty) = true
  · rw [ite_eq_left guard] at ok; contradiction
  rw [ite_eq_right guard] at ok
  let mem := m.memory.getD { pagesMin := 0, pagesMax := some 0 }
  let pages := mem.pagesMin.toNat
  let cap := (mem.pagesMax.getD 65536).toNat
  by_cases limit : (mem.is64 || decide (cap > 65536) || decide (pages > cap)) = true
  · rw [ite_eq_left limit] at ok; contradiction
  rw [ite_eq_right limit] at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at limit
  obtain ⟨g, gs, ok⟩ := unbind ok
  obtain ⟨d, ds, ok⟩ := unbind ok
  obtain ⟨f, fs, ok⟩ := unbind ok
  obtain ⟨i, is, ok⟩ := unbind ok
  obtain ⟨e, es, ok⟩ := unbind ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range'] at fs
  obtain ⟨globals, hg, wg⟩ := rows id q (fun a b => globalWord a = .ok b) gs (by
    intro a s y step
    obtain ⟨x, hit, done⟩ := unbind step
    cases Except.ok.inj done
    exact ⟨x, _, _, rfl, hit, rfl, rfl⟩)
  obtain ⟨segments, hd, wd⟩ := rows id putSegment (Active pages) ds (by
    intro a s y step
    dsimp only at step
    cases off : a.offset with
    | none => simp [off] at step
    | some x =>
      simp only [off] at step
      split at step
      next guard =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at guard
        cases Except.ok.inj step
        exact ⟨(x.toNat, a.bytes), _, _, rfl, ⟨x, off, guard.1.1, guard.1.2, rfl, guard.2⟩,
          rfl, data_bytes x.toNat a.bytes⟩
      next => contradiction)
  obtain ⟨functions, hf, wf⟩ := rows id putFunction (Identifies m im) fs (by
    intro a s y step
    obtain ⟨⟨ps,rs⟩, sig, rest⟩ := unbind step
    cases found : im.entries[a]? with
    | none => simp [found] at rest
    | some addr =>
      simp only [found] at rest
      obtain ⟨bs, types, done⟩ := unbind rest
      obtain ⟨p, r, rfl, hp, hr⟩ := tags_append types
      cases Except.ok.inj done
      exact ⟨⟨addr, p, r⟩, _, _, rfl, ⟨found, ps, rs, sig, hp, hr⟩, rfl, function_bytes hp hr addr⟩)
  obtain ⟨imports, hi, wi⟩ := rows id putImport (fun a b => importNames a = b) is (by
    intro a s y step
    cases Except.ok.inj step
    exact ⟨importNames a, _, _, rfl, rfl, rfl, import_bytes a⟩)
  obtain ⟨exports, he, we⟩ := rows Prod.fst putExport (Names m) es (by
    rintro ⟨name, kind, j⟩ ⟨parts, names⟩ y step
    dsimp only at step
    have valid := success_left step (by intro h; contradiction)
    have fresh := success_right valid (by intro h; contradiction)
    split at fresh
    next global =>
      split at fresh
      next decl found =>
        obtain ⟨ty, ht, typed⟩ := unbind fresh
        obtain ⟨b, hb, done⟩ := unbind typed
        cases Except.ok.inj done
        refine ⟨_, _, _, rfl, ?_, rfl, export_bytes j kind _ _ name⟩
        exact ⟨rfl, rfl, rfl, ite_eq_left (beq_iff_eq.mp global) ▸ ⟨decl, ty, b, found, ht, hb, rfl, rfl⟩⟩
      next => contradiction
    next other =>
      cases Except.ok.inj fresh
      refine ⟨_, _, _, rfl, ?_, rfl, export_bytes j kind _ _ name⟩
      exact ⟨rfl, rfl, rfl, ite_eq_right (mt beq_iff_eq.mpr other) ▸ ⟨rfl,rfl⟩⟩)
  have exactImports : imports = m.imports.map importNames := by
    have eq : List.Forall₂ (· = ·) (m.imports.map importNames) imports :=
      List.forall₂_map_left_iff.mpr hi
    rw [List.forall₂_eq_eq_eq] at eq
    exact eq.symm
  refine ⟨⟨pages,cap,globals,segments,functions,imports,exports⟩,
    ⟨rfl, rfl, ⟨limit.2, limit.1.2⟩, hg, hd, hf, exactImports, he⟩, ?_⟩
  have out : written e.1 = info.data.toList :=
    congrArg (fun b : ByteArray => b.data.toList) (Except.ok.inj ok)
  have n := hf.length_eq
  rw [List.length_range] at n
  simp only [id] at wg wd wf wi
  rw [← out, we, wi, wf, wd, wg]
  simp only [Contents.bytes, Contents.header, List.append_assoc, ← hg.length_eq, ← hd.length_eq,
    ← n, ← hi.length_eq, ← he.length_eq]
  simp [written, pack_contents, block, mem, pages, cap]

#print axioms describes

end LeanExe.X86.Native.Object.Info
