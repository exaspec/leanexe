module

public import Library.Numerics.Interval.Crown.Compiled
public import Library.Numerics.Interval.Crown.FwdEq
public import Verified.Master

@[expose] public section

/-!
The master theorem of the CROWN bound: the export `crownBound` of `compiled.module`, called from a
ready store on any arguments, returns without a trap an interval that `CrownSpec` describes.  An
array in memory has fewer than `2^29` elements, which gives the size premises of `crownBound_spec`.
-/

namespace Library.Numerics.Interval.Crown

open LeanExe.Pipeline Library.Numerics.Interval
open CodeLib.IEEE64 (value Finite)

theorem crownBound_export :
    ({ name := "crownBound", funcIdx := 82 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 64 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem size_of_borrowed_words {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array UInt64} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 64 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  omega

/-- `crownBound` meets `CrownSpec` on arrays of fewer than `2^64` elements. -/
theorem crownBound_spec {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hP : P.size < 2 ^ 64) :
    CrownSpec W b ns lo hi d0 p0 P K (crownBound W b ns lo hi d0 p0 P K) := by
  obtain ⟨s0123, s3, s2, s0⟩ := crownBound_sound (K := K) (d0 := d0) hW hb hn hl hh hp hP
  refine ⟨s0123, s3, s2, fun h0 => ?_, fun hV hM =>
    ⟨fun hP0 => (crownBound_accepts hW hb hn hl hh hp hP hV hM (Or.inl hP0)).2 hP0,
      fun hPb => (crownBound_accepts hW hb hn hl hh hp hP hV hM (Or.inr hPb)).1,
      fun h1 => crownBound_near hW hb hn hl hh hp hP hV hM h1,
      fun hPb h0 => crownBound_exact hW hb hn hl hh hp hP hV hM hPb h0⟩⟩
  obtain ⟨hV, f1, f2, box, props⟩ := s0 h0
  exact ⟨hV, f1, f2, box, fun a _ _ ha x hx => box (a x) (ha x hx), props⟩

#print axioms crownBound_spec

/-- **The CROWN bound.**  The export `crownBound`, called on the weights `W`, biases `b`, and
layer sizes `ns` of a network of affine maps with `tanh` between them, an input box `[lo, hi]`, the
constant `d₀` and coefficients `p₀` of a functional of the output, proposed relaxations `P`, and a
partition count `K`, returns without a trap an interval that `CrownSpec` describes: status 3
exactly for invalid input, 2 only when a proposed relaxation is not certified, and for status 0
finite ends that bound `d₀ + p₀ᵀ y⁽ᴸ⁾(v)` at every input `v` of the box, with every proposal holding
at its neuron's preactivation; valid moderate input gives status 0 without proposals, on a network
of one map ends within `affErr` of the least and largest values over the box, and, when accepted,
ends within `crownErr` of the same backward substitution and concretization in exact arithmetic with
the lines `specLines` of the specification's forward pass of interval propagation. -/
theorem crownBound_master :
    Verified.Master compiled.module compiled.tables "crownBound" compiled.crownBound.bound
      (fun _ : Array Float × Array Float × Array UInt64 × Array Float × Array Float × Float ×
        Array Float × Array Float × UInt64 => True)
      (fun x r => CrownSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.crownBound.trapFree) nofun crownBound_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, _,
      _, _, _, h6, _, _, _, h7, _⟩ _ =>
      crownBound_spec (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed_words h3)
        (size_of_borrowed h4) (size_of_borrowed h5) (size_of_borrowed h6) (size_of_borrowed h7)

#print axioms crownBound_master

end Library.Numerics.Interval.Crown
