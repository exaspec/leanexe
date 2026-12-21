module

public import DirectX86.InfoMemory

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Execution Dispatch

variable {α : Type} {m : Wasm.Module} {im : Image} {c : Contents}

theorem lookup {β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {a : α} {i : Nat}
    (rel : List.Forall₂ R xs ys) (hit : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ R a b := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : i < ys.length := rel.length_eq ▸ lt
  exact ⟨_, List.getElem?_eq_getElem bound, rel.get lt bound⟩

theorem initial_globals (m : Wasm.Module) (z : α) :
    (initial m z).globals.globals = m.globals.map (·.init) := rfl

theorem global_types {gs : List GlobalDecl} (ok : ∀ g ∈ gs, Encoding.GlobalReady g) :
    typed (gs.map (·.init)) (gs.map fun g => g.declaredType.getD .i32) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    rw [List.map_cons, List.map_cons, typed]
    refine ⟨?_, ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))⟩
    cases ok _ List.mem_cons_self <;> trivial

theorem initial_growth (m : Wasm.Module) (z : α) (mem : m.memory.isSome) :
    (initial m z).memoryCap m 0 = Execution.capacity m := by
  unfold initial Wasm.Module.initialStore Store.memoryCap Execution.capacity Wasm.Module.memoryCap
  cases h : m.memory with
  | none => simp [h] at mem
  | some d => rfl

theorem Describes.shape (h : Describes m im c) (v : Encoding.Spec.Validity.Module m)
    (fits : c.Fits) (z : α) : Shape m (initial m z) := by
  obtain ⟨pages, heap⟩ := h.initial_memory z
  constructor
  · change ((List.range (m.globals.map (·.init)).length).take m.globals.length).Nodup
    exact List.nodup_range.take
  · rw [initial_globals]
    exact global_types v.globals
  · rw [pages, ← h.capacity]
    exact fits.pages
  · exact initial_growth m z
  · rw [pages, heap]
    exact fun _ ge _ => fits.zero ge

theorem Describes.global (h : Describes m im c) (v : Encoding.Spec.Validity.Module m)
    (z : α) {i : Nat} {value : Value} (hit : (initial m z).globals.globals[i]? = some value) :
    ∃ n, c.globals[i]? = some n ∧ Represents (Bits.ofNat 64 n) value := by
  rw [initial_globals, List.getElem?_map] at hit
  obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨n, atN, eq⟩ := lookup h.globals found
  refine ⟨n, atN, ?_⟩
  cases v.globals _ (List.mem_of_getElem? found) <;> cases eq <;>
    simp [Represents, Bits.ofNat]

structure Mapped (c : Contents) (X : Setting) (v : MachineView) (l : Instance) (funds : U64) : Prop where
  base : Execution.word X v l.base.toNat l.heap
  pages : Execution.word X v (l.base.toNat + 8) (Bits.ofNat 64 c.pages)
  cap : Execution.word X v (l.base.toNat + 16) (Bits.ofNat 64 c.cap)
  table : Execution.word X v (l.base.toNat + 24) l.globals
  budget : Execution.word X v (l.base.toNat + 32) funds
  callback : Execution.word X v (l.base.toNat + 40) l.dispatch
  global : ∀ i n, c.globals[i]? = some n →
    Execution.word X v (l.globals.toNat + 8*i) (Bits.ofNat 64 n)
  heap : ∀ i, i < 65536*c.cap → mapped X v (l.heap.toNat + i) [(c.byte i).toBitVec]

theorem Describes.data (h : Describes m im c) (v : Encoding.Spec.Validity.Module m)
    (fits : c.Fits) (z : α) {X : Setting} {view : MachineView} {l : Instance} {funds : U64}
    (a : Mapped c X view l funds) : Data m X l (initial m z) view funds := by
  obtain ⟨pg, raw⟩ := h.initial_memory z
  refine ⟨h.shape v fits z, a.base, pg ▸ a.pages, h.capacity ▸ a.cap, a.table, a.budget,
    a.callback, ?_, ?_⟩
  · intro i x hit
    obtain ⟨n, pos, rep⟩ := h.global v z hit
    exact ⟨_, rep, a.global _ _ pos⟩
  · rw [raw, ← h.capacity]
    exact a.heap

#print axioms Describes.data

end LeanExe.X86.Native.Object.Info
