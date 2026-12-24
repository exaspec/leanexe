module

public import Verified.Memory.Narrow
public import Verified.Examples.Lines.DirectLines
public import Demos.RandomChoice.Proof
public import Verified.Call

@[expose] public section

namespace Verified.Memory.Lines

open LeanExe Library.Numerics.Decimal.Int64Text Demos.RandomChoice

theorem writeLine_eq (a : Array UInt64) (pos v : UInt64) :
    putLineBytes (lowBytes a) pos v = lowBytes (putLine a pos v) := by
  simp only [putLineBytes, putLine]
  rw [Verified.Reflect.loop_map lowBytes _ a
    (fun k t => t.set! (pos + k).toNat (digitByte v (digitCount v - 1 - k)))
    _ (fun _ _ => lowBytes_set _ _ _), lowBytes_set]

private def project (s : Array UInt64 × UInt64) := (lowBytes s.1, s.2)

private def fill (s : Array UInt64 × UInt64) (v : UInt64) :=
  (putLine s.1 s.2 v, s.2 + digitCount v + 1)

private def direct (s : LeanExe.Bytes × UInt64) (v : UInt64) :=
  (putLineBytes s.1 s.2 v, s.2 + digitCount v + 1)

private theorem fill_size (xs : Array UInt64) (s : Array UInt64 × UInt64) :
    (xs.foldl fill s).1.size = s.1.size := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    simp only [fill, putLine, Array.size_set!]
    refine LeanExe.Dialect.loop_induction (α := Array UInt64) (init := s.1)
      (fun _ a => a.size = s.1.size) rfl ?_
    intro k t _ ht
    simpa using ht

/-- Direct rendering is equal to the old implementation even when the
word-sized length overflows. Both versions use the same truncation. -/
theorem Choice.render_eq (xs : Array UInt64) : Choice.render xs = Demos.RandomChoice.render xs := by
  let n := textSize xs
  let init := (LeanExe.build n (fun _ => (0 : UInt64)), (0 : UInt64))
  let a := (xs.foldl fill init).1
  have sz : a.size = n.toNat := (fill_size xs init).trans (LeanExe.Dialect.build_size ..)
  have h : n = a.size.toUInt64 := by simp [sz]
  simp only [Choice.render, Demos.RandomChoice.render]
  rw [lowBytes_build (textSize xs) (fun _ => 0)]
  change (xs.foldl direct (project init)).1 = LeanExe.Bytes.build n (fun i => a[i.toNat]!)
  rw [foldMap project xs fill direct init (by intro s v; simp [direct, fill, project, writeLine_eq])]
  change lowBytes a = _
  rw [h, Demos.RandomHistogram.build_words _ (by rw [sz]; exact n.toNat_lt)]
  simp [lowBytes]
  apply Array.toList_inj.mp
  simp

/-- This array is used only by the proof. The optimized histogram scans
the original counts in both loops and pads missing entries with zero. -/
private def bins (xs : Array UInt64) :=
  ((List.range 10).map fun i => xs.getD i 0).toArray

private theorem bins_fold {α : Type} (xs : Array UInt64) (s : α) (step : α → UInt64 → α) :
    (bins xs).foldl step s = LeanExe.loop 10 s (fun i a => step a xs[i.toNat]!) := by
  rw [← Array.foldl_toList, bins, List.toList_toArray, List.foldl_map]
  suffices ∀ n : Nat, n ≤ 10 →
      (List.range n).foldl (fun a i => step a (xs.getD i 0)) s =
      Nat.fold n (fun i _ a => step a xs[(UInt64.ofNat i).toNat]!) s from this 10 le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have e : xs.getD n 0 = xs[(UInt64.ofNat n).toNat]! := by
      rw [UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega)]
      simp only [getElem!_def, Array.getD_eq_getD_getElem?]
      cases xs[n]? <;> rfl
    rw [List.range_succ, List.foldl_append, ih (by omega), Nat.fold_succ, List.foldl_cons,
      List.foldl_nil, e]

theorem Histogram.render_eq (xs : Array UInt64) :
    Histogram.render xs = Demos.RandomHistogram.renderSpec xs := by
  have h : Histogram.render xs = Choice.render (bins xs) := by
    simp only [Choice.render, textSize]
    rw [bins_fold, bins_fold]
    rfl
  rw [h, Choice.render_eq, Demos.RandomChoice.render_eq _ (by simp [bins])]
  simp [Demos.RandomChoice.renderSpec, bins, List.flatMap_map,
    Demos.RandomHistogram.renderSpec]

theorem Histogram.length_eq (xs : Array UInt64) :
    (Histogram.length xs).toNat =
      (LeanExe.loop 10 (#[] : Array UInt64) fun m t =>
        Demos.RandomHistogram.appendLine t xs[m.toNat]!).size := by
  have e : Histogram.length xs = textSize (bins xs) := by
    unfold textSize
    rw [bins_fold]
    rfl
  rw [e, textSize_eq _ (by simp [bins]), ← Array.length_toList, Demos.RandomHistogram.render_text]
  simp [bins, textWords, lineWords, List.flatMap_map]

/-- Both bounds charge just the returned buffer. In particular the
number of invocations of the moved line writer adds no allocation. -/
theorem Choice.callSpec :
    CallSpec Choice.compiled.module [] 9 Demos.RandomChoice.renderSpec
      (fun xs => Verified.Bytes.allocationCost (textSize xs).toNat) := by
  rw [← funext Choice.compiled.render.bound_eq]
  exact (ImplementsTables.call (.ofA Choice.compiled.render.trapFree)
    Choice.compiled.tables nofun).spec
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs ⟨_, _, hxs⟩ =>
      (Choice.render_eq xs).trans (Demos.RandomChoice.render_eq xs (by have := hxs.values.1; omega))

theorem Histogram.callSpec :
    CallSpec Histogram.compiled.module [] 9 Demos.RandomHistogram.renderSpec
      (fun xs => Verified.Bytes.allocationCost (Histogram.length xs).toNat) := by
  rw [← funext Histogram.compiled.render.bound_eq]
  exact (ImplementsTables.call (.ofA Histogram.compiled.render.trapFree)
    Histogram.compiled.tables nofun).spec
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs _ => Histogram.render_eq xs

end Verified.Memory.Lines
