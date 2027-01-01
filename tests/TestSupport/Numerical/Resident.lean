module

public import TestSupport.Numerical.Batches
public import TestSupport.Numerical.Reuse

@[expose] public section

open Wasm LeanExe.Pipeline LeanExe.Runtime

namespace Performance.Numerical.Resident

abbrev Vec := Array Float32
abbrev Params (α : Type) := Vec × Vec × Vec × UInt64 × α × Moved Vec

def region (p : UInt64) (x : Vec) := (p.toNat, 8 * ((words x).size + 1))

structure Read (h : Heap) (s : Store Unit) (out p : UInt64) (x : Vec) : Prop where
  data : h.Borrowed s p (words x)
  apart : regionsDisjoint (region p x) (block s out)

variable {h h' : Heap} {s s' : Store Unit} {p d d' : UInt64} {x y b z : Vec}

theorem fresh (hx : h.Borrowed s p (words x)) (a : h.NewArray s h' s' d (words z)) :
    Read h' s' d p x :=
  ⟨a.borrowed _ _ hx, a.borrowedApart _ _ hx⟩

theorem retained (hx : Read h s d p x) (ok : h'.At s')
    (keeps : h.Keeps s [block s d] h' s' [block s' d']) : Read h' s' d' p x := by
  obtain ⟨data, apart⟩ := keeps.borrowed ok hx.data (by simpa [region] using hx.apart)
  exact ⟨data, apart _ (List.mem_singleton_self _)⟩

structure State (h : Heap) (s : Store Unit) (a w c d : UInt64) (x y b z : Vec) : Prop where
  ready : h.At s
  first : Read h s d a x
  second : Read h s d w y
  third : Read h s d c b
  out : h.Owned s d (words z)

variable {a w c k : UInt64} {α : Type} [Scalar α] {v : α} {tag : Value}

def parameters (a w c k : UInt64) (tag : Value) (d : UInt64) : List Value :=
  [.i64 a, .i64 w, .i64 c, .i64 k, tag, .i64 d]

theorem State.args (t : State h s a w c d x y b z) (hv : Scalar.values v = [tag]) :
    Represent.borrowed h s (parameters a w c k tag d) ((x, y, b, k, v, ⟨z⟩) : Params α) :=
  ⟨[.i64 a], [.i64 w, .i64 c, .i64 k, tag, .i64 d], rfl, ⟨a, rfl, t.first.data⟩,
   [.i64 w], [.i64 c, .i64 k, tag, .i64 d], rfl, ⟨w, rfl, t.second.data⟩,
   [.i64 c], [.i64 k, tag, .i64 d], rfl, ⟨c, rfl, t.third.data⟩,
   [.i64 k], [tag, .i64 d], rfl, rfl, [tag], [.i64 d], rfl, hv.symm,
   d, rfl, t.out⟩

theorem moved (a w c k d : UInt64) (s : Store Unit) (x y b z : Vec)
    (hv : Scalar.values v = [tag]) :
    Represent.moves s (parameters a w c k tag d) ((x, y, b, k, v, ⟨z⟩) : Params α) = [d] := by
  change Represent.moves s ([tag, .i64 d].drop (Scalar.values v).length) (Moved.mk z) = [d]
  rw [hv]
  rfl

theorem State.apart (t : State h s a w c d x y b z) (v : α) (tag : Value) :
    Separate s [d] (Represent.reads s (parameters a w c k tag d)
      ((x, y, b, k, v, ⟨z⟩) : Params α)) := by
  change Separate s [d] [region a x, region w y, region c b]
  simp only [Separate, Apart, List.map_singleton, List.pairwise_singleton, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]
  exact ⟨t.first.apart, t.second.apart, t.third.apart⟩

variable {m : Module} {idx : Nat} {env : HostEnv Unit}

def Satisfies (m : Module) (idx : Nat) (f : Params α → Vec) : Prop :=
  ImplementsA false m idx f (fun _ h s => h.Within s m 0) (fun _ h _ h' _ => h'.top.toNat ≤ h.top.toNat)

theorem invoke {f : Params α → Vec} {answer : Vec} (call : Satisfies m idx f)
    (t : State h s a w c d x y b z) (hv : Scalar.values v = [tag])
    (cap : s.memoryCap m 0 ≤ 65535) (room : h.Within s m 0)
    (result : f (x, y, b, k, v, ⟨z⟩) = answer) :
    Runs false env m idx s (parameters a w c k tag d).reverse fun final out =>
      ∃ last : Heap, ∃ dst, out = [.i64 dst] ∧ State last final a w c dst x y b answer ∧
        last.top.toNat ≤ h.top.toNat ∧ final.memoryCaps = s.memoryCaps := by
  have mv := moved a w c k d s x y b z hv
  refine (call env s h _ _ t.ready room (t.args hv) (by rw [mv]; exact t.apart v tag) cap).mono ?_
  rintro final out ⟨last, ready, val, caps, frame, growth⟩
  rw [result] at val frame
  obtain ⟨q, eq, owned⟩ := (show ∃ q, out.reverse = [.i64 q] ∧ last.Owned final q (words answer) from val)
  rw [mv, eq] at frame
  have keep : h.Keeps s [block s d] last final [block final q] :=
    (Heap.Keeps.implements (moved := [d]) (y := answer) (values := [.i64 q])).mpr frame
  exact ⟨last, q, by simpa using congrArg List.reverse eq,
    ⟨ready, retained t.first ready keep, retained t.second ready keep, retained t.third ready keep,
      owned⟩, growth, caps⟩

#print axioms invoke

end Performance.Numerical.Resident
