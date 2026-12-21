module

public import DirectX86.InfoCopy

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open _root_.X86 _root_.X86.User _root_.X86.Demo Execution Dispatch

variable {m : Wasm.Module} {im : Image} {c : Contents} {s : Site} {X : Setting} {v : MachineView}

theorem Describes.install (h : Describes m im c) (fits : c.Fits)
    (placed : Placed s m im) (fresh : Fresh m s X v) :
    let w := c.install s.instancePtr s.budget v
    Writes X (touched m s) v w ∧ Mapped c X w s.instancePtr s.budget := by
  have hg : s.context.apart (s.globals m) := placed.context List.mem_cons_self
  have hd : s.context.apart (s.heap m) := placed.context (by simp)
  have gd := placed.heap
  let fields := c.fields s.instancePtr s.budget
  have flen : 8*fields.length = s.context.size := rfl
  have glen : 8*c.words.length = (s.globals m).size := by
    simp [Contents.words, Site.globals, h.globals.length_eq]
  obtain ⟨wa, a⟩ := fresh.context.put fresh.apart flen
  obtain ⟨wb, b⟩ := (fresh.globals.keep wa hg.symm).put fresh.apart glen
  have bounds : ∀ x ∈ c.segments, x.1 + x.2.length ≤ (s.heap m).size := by
    intro x hx
    have bound := fits.segments _ hx
    have limit := fits.pages
    rw [Site.heap, ← h.capacity]
    dsimp only
    omega
  have heap := (fresh.heap.keep wa hd.symm).keep wb gd.symm
  obtain ⟨wc, d⟩ := copy_segments heap fresh.apart bounds
  have al := (word_bytes_length fields).trans flen
  have bl := (word_bytes_length c.words).trans glen
  have header := wc.region hd al (wb.region hg al a)
  have table := wc.region gd bl b
  constructor
  · refine (wa.weaken ?_).trans ((wb.weaken ?_).trans (wc.weaken ?_))
    · exact fun i hi => ⟨s.context, List.mem_cons_self, hi⟩
    · exact fun i hi => ⟨s.globals m, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
    · exact fun i hi => ⟨s.heap m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hi⟩
  · refine ⟨header.words (i := 0) rfl, header.words (i := 1) rfl, header.words (i := 2) rfl,
      header.words (i := 3) rfl, header.words (i := 4) rfl, header.words (i := 5) rfl, ?_, ?_⟩
    · intro i n atN
      apply table.words
      rw [Contents.words, List.getElem?_map, atN]
      rfl
    · rw [h.capacity]
      exact d

theorem clear_stack (placed : Placed s m im) : clear (touched m s) s.stack := by
  intro i hi
  rintro ⟨r, hr, inside⟩
  exact (placed.stack (List.mem_cons_of_mem _ hr)).exclude hi inside

#print axioms Describes.install

end LeanExe.X86.Native.Object.Info
