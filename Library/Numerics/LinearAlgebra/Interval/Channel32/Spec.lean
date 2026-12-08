module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec
public import CodeLib.IEEE32.Roundoff

@[expose] public section

/-!
The real specification of the binary32 channel contraction.  A binary32 word denotes the real
`v32 x`, its IEEE32 value; `mat32 m n W` is the matrix of `m` rows and `n` columns that `W` stores
by rows, `vec32 m b` the bias, and `col32 s k n xs` box `k` of `s` boxes of `n` elements stored
with the channel first, element `j` at `j s + k`, as `col` of the interval channel contractions
reads binary64 words.  The exact ends of coordinate `i` on box `k` are `affLower` and `affUpper` of
the interval affine maps on these reals.  An output word holds the lower end in its low 32 bits
(`lowEnd`) and the upper end in its high 32 bits (`highEnd`).  `Valid` states the input checks of
output `(i, k)`: the dimensions below `2^32`, `t = m s`, and finite elements with ordered ends in
row `i`, box `k`, and the bias `bᵢ`.  `Within` states the limits, `n < 2^16` and magnitudes at
most `2^50`, and `Accepts` is both.  `Meets` states the kernel's words for arrays of the lengths
that `Shaped` gives: `0x7FC000007FC00000` exactly when `Valid` fails, `0xFFC00000FFC00000`
exactly when `Valid` holds and `Within` fails, and for an accepted output, ends that enclose the
exact ends within `dist`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open CodeLib.IEEE32 (value Finite)

/-- The real value of a binary32 float. -/
noncomputable def v32 (x : Float32) : ℝ := value x.toBits

/-- The matrix of `m` rows and `n` columns that `W` stores by rows. -/
noncomputable def mat32 (m n : ℕ) (W : Array Float32) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => v32 W[i.val * n + j.val]!

/-- The values of the first `m` elements of `b`. -/
noncomputable def vec32 (m : ℕ) (b : Array Float32) : Fin m → ℝ := fun i => v32 b[i.val]!

/-- Box `k` of `s` boxes of `n` elements stored with the channel first. -/
noncomputable def col32 (s k n : ℕ) (xs : Array Float32) : Fin n → ℝ :=
  fun j => v32 xs[j.val * s + k]!

/-- The lower end of an output word: the float of its low 32 bits. -/
def lowEnd (w : UInt64) : Float32 := Float32.ofBits (w % 4294967296).toUInt32

/-- The upper end of an output word: the float of its high 32 bits. -/
def highEnd (w : UInt64) : Float32 := Float32.ofBits (w / 4294967296).toUInt32

/-- A float that the program's check `|x| ≤ 2^50` accepts. -/
def Small (x : Float32) : Prop := Finite x.toBits ∧ |v32 x| ≤ 2 ^ 50

/-- Valid input of output `(i, k)`: `n`, `m`, and `s` below `2^32`, `t = m s`, and finite elements
with `lo ≤ hi` in the bias `bᵢ`, row `i`, and box `k`. -/
def Valid (W b lo hi : Array Float32) (m n s t i k : ℕ) : Prop :=
  n < 2 ^ 32 ∧ m < 2 ^ 32 ∧ s < 2 ^ 32 ∧ t = m * s ∧ Finite b[i]!.toBits ∧
    ∀ j < n, Finite W[i * n + j]!.toBits ∧ Finite lo[j * s + k]!.toBits ∧
      Finite hi[j * s + k]!.toBits ∧ v32 lo[j * s + k]! ≤ v32 hi[j * s + k]!

/-- The limits of output `(i, k)`: `n < 2^16` and magnitudes at most `2^50` in the bias `bᵢ`,
row `i`, and box `k`. -/
def Within (W b lo hi : Array Float32) (n s i k : ℕ) : Prop :=
  n < 2 ^ 16 ∧ |v32 b[i]!| ≤ 2 ^ 50 ∧
    ∀ j < n, |v32 W[i * n + j]!| ≤ 2 ^ 50 ∧ |v32 lo[j * s + k]!| ≤ 2 ^ 50 ∧
      |v32 hi[j * s + k]!| ≤ 2 ^ 50

/-- The checks of output `(i, k)`: `n < 2^16`, `m` and `s` below `2^32`, `t = m s`, the bias `bᵢ`
small, and in row `i` and box `k` small elements with `lo ≤ hi`; `Valid` and `Within` together
(`accepts_iff`). -/
def Accepts (W b lo hi : Array Float32) (m n s t i k : ℕ) : Prop :=
  n < 2 ^ 16 ∧ m < 2 ^ 32 ∧ s < 2 ^ 32 ∧ t = m * s ∧ Small b[i]! ∧
    ∀ j < n, Small W[i * n + j]! ∧ Small lo[j * s + k]! ∧ Small hi[j * s + k]! ∧
      v32 lo[j * s + k]! ≤ v32 hi[j * s + k]!

theorem accepts_iff (W b lo hi : Array Float32) (m n s t i k : ℕ) :
    Accepts W b lo hi m n s t i k ↔ Valid W b lo hi m n s t i k ∧ Within W b lo hi n s i k := by
  constructor
  · rintro ⟨hn, hm, hs, ht, ⟨fb, bb⟩, h⟩
    exact ⟨⟨by omega, hm, hs, ht, fb, fun j hj => ⟨(h j hj).1.1, (h j hj).2.1.1, (h j hj).2.2.1.1,
      (h j hj).2.2.2⟩⟩, hn, bb, fun j hj => ⟨(h j hj).1.2, (h j hj).2.1.2, (h j hj).2.2.1.2⟩⟩
  · rintro ⟨⟨-, hm, hs, ht, fb, h⟩, hn, bb, h'⟩
    exact ⟨hn, hm, hs, ht, ⟨fb, bb⟩, fun j hj => ⟨⟨(h j hj).1, (h' j hj).1⟩,
      ⟨(h j hj).2.1, (h' j hj).2.1⟩, ⟨(h j hj).2.2.1, (h' j hj).2.2⟩, (h j hj).2.2.2⟩⟩

/-- The arrays have the lengths of the shape: `W` of `m n` elements, `b` of `m`, and `lo` and `hi`
of `s n`. -/
def Shaped (W b lo hi : Array Float32) (m n s : ℕ) : Prop :=
  W.size = m * n ∧ b.size = m ∧ lo.size = s * n ∧ hi.size = s * n

/-- The distance bound of an end: `(K + 4) (S + |b| + 2^-125) / 2^22` for `K` terms, the
magnitude `S`, and the bias's magnitude `|b|`. -/
noncomputable def dist (K : ℕ) (S β : ℝ) : ℝ := (K + 4) * (S + β + 1 / 2 ^ 125) / 2 ^ 22

open Library.Numerics.LinearAlgebra.Interval (magnitude) in
open Library.Numerics.LinearAlgebra.Interval.Affine (affLower affUpper) in
open scoped Matrix in
/-- What the `t` output words `r` of the contraction of `W`, `b`, `lo`, `hi` with dimensions `m`,
`n`, `s` satisfy when the arrays have the lengths of the shape: `t` words; output `e` is the word
`0x7FC000007FC00000` exactly when the input of row `e / s` and box `e % s` is not `Valid`, and the
word `0xFFC00000FFC00000` exactly when it is valid but not `Within` the limits; and for every row
`i < m` and box `k < s` whose checks pass, output `i s + k` lies below `t` and holds finite ends
that lie at or beyond the exact ends of coordinate `i` of `W z + b` over box `k`, contain that
coordinate for every `z` of the box, and lie within `dist n Sᵢₖ |bᵢ|` of the exact ends,
`Sᵢₖ = Σⱼ |Wᵢⱼ| max(|lⱼ|, |uⱼ|)`.  For arrays of other lengths it states nothing. -/
def Meets (W b lo hi : Array Float32) (m n s t : ℕ) (r : Array UInt64) : Prop :=
  Shaped W b lo hi m n s →
  r.size = t ∧
    (∀ e < t, (r[e]! = 9205357640488583168 ↔ ¬Valid W b lo hi m n s t (e / s) (e % s)) ∧
      (r[e]! = 18428729679490842624 ↔
        Valid W b lo hi m n s t (e / s) (e % s) ∧ ¬Within W b lo hi n s (e / s) (e % s))) ∧
    ∀ (i : Fin m) (k : ℕ), k < s → Accepts W b lo hi m n s t i k →
      let w := r[i.val * s + k]!
      let M := mat32 m n W
      let c := vec32 m b
      let l := col32 s k n lo
      let u := col32 s k n hi
      i.val * s + k < t ∧
      Finite (lowEnd w).toBits ∧ Finite (highEnd w).toBits ∧
      v32 (lowEnd w) ≤ affLower M c l u i ∧ affUpper M c l u i ≤ v32 (highEnd w) ∧
      (∀ z ∈ Set.Icc l u, (M *ᵥ z + c) i ∈ Set.Icc (v32 (lowEnd w)) (v32 (highEnd w))) ∧
      affLower M c l u i - v32 (lowEnd w) ≤ dist n (magnitude (M i) l u) |c i| ∧
      v32 (highEnd w) - affUpper M c l u i ≤ dist n (magnitude (M i) l u) |c i|

end Library.Numerics.LinearAlgebra.Interval.Channel32
