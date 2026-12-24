module

public import Demos.ATC.ReopeningInput
public import Demos.ATC.FindingsExport

@[expose] public section

namespace Demos.ATC.Reopening.Input

open Wasm Demos.ATC.Findings

variable (env : HostEnv Unit) (store : Store Unit)

def Combines (xs : List UInt64) (grade : UInt64) : Prop :=
  ∃ ys : List Outcome, ys.map Demos.ATC.Findings.code = xs ∧
    Checks Demos.ATC.Findings.compiled.module env store 5 ys grade

theorem combines_fuse {α : Type} {as : List α} (ne : as ≠ []) {value : α → UInt64}
    (valid : ∀ a, value a = 1 ∨ value a = 2) :
    Combines env store (as.map value) (fuse (as.map value)) := by
  let read (a : α) := if value a = 1 then Outcome.met else Outcome.failed
  let ys := as.map read
  have nonempty : ys ≠ [] := by simp [ys, ne]
  have words : ys.map Demos.ATC.Findings.code = as.map value := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    change Demos.ATC.Findings.code (read a) = value a
    unfold read
    rcases valid a with h | h <;> rw [h] <;> rfl
  refine ⟨ys, words, ?_⟩
  suffices result ys = fuse (as.map value) by
    rw [← this]
    exact checks env store 5 ys
  obtain ⟨low, high, empty, same⟩ := characterize ys
  have all (x : Outcome) :
      result ys = Demos.ATC.Findings.code x ↔
        ∀ w ∈ as.map value, w = Demos.ATC.Findings.code x := by
    rw [same, ← words]
    simp only [Uniform, ne_eq, nonempty, not_false_eq_true, true_and, List.forall_mem_map, code_inj]
  have first := (all .met).trans (fuse_one _).symm
  have second := (all .failed).trans (fuse_two (by simpa using ne)).symm
  have ready : result ys ≠ 3 := by
    intro h
    obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil as ne
    have p : value a = 3 := (all .pending).mp h _ (List.mem_map_of_mem m)
    rcases valid a with e | e <;> rw [e] at p <;> contradiction
  have range : fuse (as.map value) = 1 ∨ fuse (as.map value) = 2 ∨ fuse (as.map value) = 4 := by
    unfold fuse
    split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  simp only [Demos.ATC.Findings.code] at first second
  have inhabited := mt empty.mp nonempty
  grind

theorem input_combines (o : Observation) (v : UInt64) :
    let f := inputFindings o v
    let reports := reportChoices o
    let selections := selectionChoices o
    Combines env store (reports.map authorityCode) f.authority ∧
    Combines env store (reports.map (matchingCode v o.reported)) f.matching ∧
    Combines env store (selections.map fun s => (selectionReply s).a) f.selector ∧
    Combines env store (selections.map fun s => (selectionReply s).b) f.coordination ∧
    Combines env store (selections.map fun s => (selectionReply s).c) f.wind ∧
    Combines env store (selections.map fun s => (selectionReply s).d) f.procedures ∧
    ∀ i, Combines env store ((categoryChoices o i).map (categoryCode i)) (categoryWord o i) := by
  obtain ⟨r, hr⟩ := exists_fits o
  have reports := List.ne_nil_of_mem ((report_group o).1 r hr)
  have selections := List.ne_nil_of_mem ((selection_group o).1 r hr)
  exact ⟨combines_fuse env store reports authorityCode_valid,
    combines_fuse env store reports (matchingCode_valid v o.reported),
    combines_fuse env store selections fun s => (selectionReply_valid s).1,
    combines_fuse env store selections fun s => (selectionReply_valid s).2.1,
    combines_fuse env store selections fun s => (selectionReply_valid s).2.2.1,
    combines_fuse env store selections fun s => (selectionReply_valid s).2.2.2,
    fun i => combines_fuse env store (categoryChoices_ne o i) (categoryCode_valid i)⟩

end Demos.ATC.Reopening.Input
