module

public import Library.Numerics.Interval.Cells.Compiled
public import Library.Numerics.Interval.Cells.SpreadProof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the cell family: each export of `compiled.module`, called from a ready store
on any arguments, returns without a trap a result that the relations of `Spec.lean` describe.  An
array argument in memory has fewer than `2^29` elements, which gives the bound `2^63` on the sizes
that the native theorems of `Proof.lean` take.
-/

namespace Library.Numerics.Interval.Cells

open LeanExe.Pipeline

theorem cellBounds_export :
    ({ name := "cellBounds", funcIdx := 16 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem regionBound_export :
    ({ name := "regionBound", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem slope_export :
    ({ name := "slope", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem spread_export :
    ({ name := "spread", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 63 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- The export `cellBounds`, called on arrays `x`, `lo`, `hi`, and `M`, returns a record
`(status, lows, highs)` that `CellBoundsSpec` describes: status 1 exactly for invalid input; for
status 0, valid input and, for each cell `i`, an interval `[lows[i], highs[i]]` that holds
`[lo_i - M_i h_i, hi_i + M_i h_i]` within the rounding allowance `slack` and contains `f t` for every
real `t` of `[x_i, x_{i+1}]` and every `f` that meets the certificate; status 0 for valid input of
moderate magnitude; and no status other than 0, 1, and 3. -/
theorem cellBounds_master :
    Verified.Master compiled.module compiled.tables "cellBounds" compiled.cellBounds.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float => True)
      (fun p r => CellBoundsSpec p.1 p.2.1 p.2.2.1 p.2.2.2 r) :=
  .of_trapFree (.ofA compiled.cellBounds.trapFree) nofun cellBounds_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, h4⟩ _ =>
      cellBounds_sound (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4)

#print axioms cellBounds_master

/-- The export `regionBound`, called on arrays `x`, `lo`, `hi`, and `M` and floats `a` and `b`,
returns an interval with a status that `RegionBoundSpec` describes: status 1 exactly for invalid
input and status 2 exactly for valid input with a query outside `[x_0, x_n]` or malformed; for
status 0, a finite interval that contains `f t` for every real `t` of `[a, b]` and every `f` that
meets the certificate, with each end within `slack` of the exact bound of a cell that meets
`[a, b]`; status 0 for a valid query on valid input of moderate magnitude; and no status other than
0, 1, 2, and 3. -/
theorem regionBound_master :
    Verified.Master compiled.module compiled.tables "regionBound" compiled.regionBound.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Float × Float => True)
      (fun p r => RegionBoundSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.regionBound.trapFree) nofun regionBound_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _⟩ _ =>
      regionBound_sound (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4)

#print axioms regionBound_master

/-- The export `slope`, called on an interval `d`, returns `max (-d.lo) d.hi` for an accepted `d`
with finite ends, which bounds `|y|` for every `y` of `d`, and -1 for a rejected `d`. -/
theorem slope_master :
    Verified.Master compiled.module compiled.tables "slope" compiled.slope.bound
      (fun _ : Interval => True) (fun d s => SlopeSpec d s) :=
  .of_trapFree (.ofA compiled.slope.trapFree) nofun slope_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ d _ _ => slope_sound d

#print axioms slope_master

/-- The export `spread`, called on arrays `x`, `lo`, `hi`, and `M`, returns a record
`(status, value)` that `SpreadSpec` describes: status 1 exactly for invalid input; for status 0,
valid input and a finite value at least `hi_i - lo_i + 2 M_i h_i` for every cell `i`, so at least
the spread (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Appendix F), which bounds
`|f t - g t|` on `[x_0, x_n]` for any two functions that meet the certificate and lies within the
rounding allowances of one such width; status 0 for valid input of moderate magnitude; and no
status other than 0, 1, and 3. -/
theorem spread_master :
    Verified.Master compiled.module compiled.tables "spread" compiled.spread.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float => True)
      (fun p r => SpreadSpec p.1 p.2.1 p.2.2.1 p.2.2.2 r) :=
  .of_trapFree (.ofA compiled.spread.trapFree) nofun spread_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, h4⟩ _ =>
      spread_sound (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4)

#print axioms spread_master

end Library.Numerics.Interval.Cells
