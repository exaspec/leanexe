module

public import DirectX86.RefTrace

/-! Discharge the induction step for each of the three field kinds. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {X : Setting} {l : Layout} {m : Wasm.Module}
  {s : Snapshot α} {r : IntRegs} {v : MachineView} {base : U64}

theorem release_layout {one two three rest : List UInt8}
    (h : Valid m l) (middle : l.middle = nullCode one two three rest)
    (size : rest.length = 651) (tail : l.middle.drop 448 = releaseBytes) :
    (selectedCode one two three).length = 448 ∧ l.middle = liveCode one two three := by
  have eq : l.middle = selectedCode one two three ++ (rest ++ jumpZero) := by
    rw [middle, nullCode, nullBytes, selectedCode]
    simp only [List.append_assoc]
  have len := h.body
  rw [eq, List.length_append, List.length_append, size, show jumpZero.length = 5 from rfl] at len
  have head : (selectedCode one two three).length = 448 := by omega
  refine ⟨head, ?_⟩
  rw [eq, ← head, List.drop_left] at tail
  rw [eq, liveCode, tail]

theorem link_path (h : Valid m l) (data : Resources X l base s r v)
    (init : l.Here X 86 (tested s.ws) r v)
    (code : ReadWrite l.n (tested s.ws) s.linked.ws l.middle 172 s.requests
      (sum (s.header 40) 0) s.st.mem.pages 1 (s.ws 2).toBitVec 6201) :
    Reaches X (fun b w => l.Here X 1190 s.linked.ws b w ∧ preserve r b ∧
      Update X l.sp l.n (s.dest base) (s.ws 2).toBitVec v w) 172 r v := by
  have run := code X l.start l.sp r v (l.pre ++ l.first.map UInt8.toBitVec)
    (l.last.map UInt8.toBitVec ++ l.post) base
  have place := data.place
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc,
    List.length_append, List.length_map, h.first, h.body, Nat.add_assoc] at run init place ⊢
  exact run init data.reads place (by simpa only [Nat.add_assoc] using data.field.low)

theorem body_scan (h : Valid m l) (scalar : ScalarCode l) (layout : Nullable m l)
    (tail : l.middle.drop 448 = releaseBytes) (room : 16 ≤ l.n)
    (env : Wasm.HostEnv α) (a : Snapshot α) r v :
    Body X l m env (nullBody release) (Progress X l base a r v) 2 := by
  intro fuel s b w enough idx lt progress init
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k+2 := ⟨fuel-2, by omega⟩
  cases progress.1 with
  | done eq => rw [eq] at lt; exact False.elim (Nat.lt_irrefl _ lt)
  | scalar mask clear next =>
    refine .more (skip_path h scalar clear init) ?_
    rintro c u ⟨atEnd, keep, out⟩
    refine .done ⟨s.skip, idx.skip, rfl, rfl, ?_, atEnd, ?_⟩
    · exact progress_next progress lt (next.frame keep out) rfl
        (by rw [Snapshot.scanStep, ite_eq_left clear]) keep (.inr ⟨fun h => h.1 clear, out⟩)
    · intro rest
      exact idx.unmarked m env _ rest (k+2) mask clear
  | null f nil ptr next =>
    obtain ⟨one, two, three, updateCode, size, middle, step⟩ := layout
    have run := step s.ps s.ls s.skip.ws idx.params idx.locals f.object idx.index
    obtain ⟨source, read⟩ := null_read idx f.mask f.marked run size room env (k+1) release
      f.pages f.safe nil
    rw [← middle] at read
    refine .more (read_path h ptr f.low init read) ?_
    rintro c u ⟨atEnd, keep, out⟩
    refine .done ⟨s.nullRead, idx.nullRead, rfl, rfl, ?_, atEnd, source⟩
    exact progress_next progress lt (next.frame keep out) rfl
      (by rw [Snapshot.scanStep, ite_eq_right f.marked, ite_eq_left nil]) keep
      (.inr ⟨fun h => h.2 nil, out⟩)
  | link res next =>
    obtain ⟨one, two, three, updateCode, size, middle, step⟩ := layout
    obtain ⟨len, eq⟩ := release_layout h middle size tail
    have f := res.field
    have run := step s.ps s.ls s.skip.ws idx.params idx.locals f.object idx.index
    have code := live_path f.marked res.live run room f.pages f.safe len
    rw [← eq] at code
    refine .more (link_path h res init code) ?_
    rintro c u ⟨atEnd, keep, update⟩
    refine .done ⟨s.linked, idx.linked, rfl, rfl, ?_, atEnd,
      live_source idx res.head f.mask f.marked res.live run f.pages f.safe env k⟩
    exact progress_next progress lt ((next u update).frame keep .refl) rfl
      (by rw [Snapshot.scanStep, ite_eq_right f.marked, ite_eq_right res.live.nonzero]) keep
      (.inl ⟨⟨f.marked, res.live.nonzero⟩, update⟩)

#print axioms release_layout
#print axioms link_path
#print axioms body_scan

end LeanExe.X86.Loop
