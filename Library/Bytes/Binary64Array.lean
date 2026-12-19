module

public import Library.Bytes.LittleEndian
public import LeanExe.ProofKit.F64Bits
public import LeanExe.ProofKit.Memory

@[expose] public section

/-! Arrays of binary64 values as bytes.  An `Array Float` is stored in WebAssembly memory as the
words `xs.map Float.toBits`, eight bytes to a word in little-endian order.  `Encodes b xs` states
that the bytes `b` are those words and nothing else: `b` has `8 * xs.size` bytes, and byte `8 i + k`
of `b` is byte `k` of `xs[i].toBits`, counting from the least significant (`encodes_iff`);
equivalently, `b` has `8 * xs.size` bytes and word `i` of `b` is `xs[i].toBits`
(`encodes_iff_words`).

`check b xs` decides `Encodes b xs` (`check_eq_agree_iff`) and reports why it fails.  The bytes are
malformed when they are the bytes of no array of floats (`malformed_iff`): their size is not a
multiple of 8, or a word is a NaN other than `Wasm.IEEE64.canonicalNaN`, which is the bits of no
`Float`, since Lean's model of `Float` has a single NaN (`exists_toBits_iff`,
`malformed_iff_words`).  The bytes differ from `xs` when they are the bytes of another array
(`differs_iff`): their words are the bits of floats, and their number differs from `xs.size` or a
word differs from the bits of its element (`differs_iff_words`).  The comparison is of bits, so it
distinguishes `+0.0` from `-0.0`, and the word of the canonical NaN agrees with every NaN element,
whose bits it is (`LeanExe.ProofKit.F64Bits.toBits_canonical`).  `check` reports the first fault in
this order: a size that is not a multiple of 8, the first word outside the bits of floats, a
different number of words, and the first different word (`check_of_size` to `check_wordMismatch`).

The passes of `check` walk the list of bytes eight at a time, and the list of elements, by structural
recursion whose recursive calls are the results of their branches, and they are public because the
kernel evaluates `check` in the modules that import this one.  `decide +kernel` of `Encodes b xs`,
for a literal `b` such as the one that `binary_file%` of `LeanExe/Pipeline/FileBytes.lean` gives,
takes steps in proportion to the bytes once the kernel has the list of `xs` and the bits of its
elements, and it computes no length on the way to `agree`.  The list of `Array.ofFn f` is a chain of
`List.concat`, which the kernel walks in time quadratic in its length, so a proof about such an array
first rewrites it with `← List.toArray_ofFn`.  `Encodes.read64_eq` reads an element's bits from a
memory that holds its bytes. -/

namespace Library.Bytes.Binary64Array

/-- `b` is the bits of the elements of `xs`, eight bytes to an element in little-endian order, and
nothing else. -/
def Encodes (b : ByteArray) (xs : Array Float) : Prop :=
  b = Library.Bytes.bytes (xs.map Float.toBits) (8 * xs.size)

/-- The word whose bytes are `bs`, the least significant first. -/
def wordOf (bs : List UInt8) : UInt64 :=
  UInt64.ofNat (bs.foldr (fun c acc => c.toNat + 256 * acc) 0)

/-- Word `i` of `b`: bytes `8 i` to `8 i + 7`, the least significant first, as `Wasm.Mem.read64`
reads them (`read64_eq_wordAt`).  A byte past the end reads as 0. -/
def wordAt (b : ByteArray) (i : Nat) : UInt64 :=
  wordOf ((List.range 8).map fun k => b.data[8 * i + k]!)

/-- The outcome of `check b xs`. -/
inductive Verdict where
  /-- `Encodes b xs`. -/
  | agree
  /-- The size of `b`, which is not a multiple of 8. -/
  | partialWord (size : Nat)
  /-- The index and the value of the first word of `b` that is a NaN other than the canonical
  NaN. -/
  | noncanonicalNaN (index : Nat) (word : UInt64)
  /-- The number of words of `b` and the number of elements of `xs`, which differ. -/
  | countMismatch (words elements : Nat)
  /-- The first index at which the word of `b` differs from the bits of the element of `xs`, the
  word, and the bits. -/
  | wordMismatch (index : Nat) (found expected : UInt64)
deriving DecidableEq, Repr

/-- `b` is the bytes of no array of floats. -/
def Verdict.malformed : Verdict → Bool
  | .partialWord _ | .noncanonicalNaN _ _ => true
  | _ => false

/-- `b` is the bytes of an array of floats other than `xs`. -/
def Verdict.differs : Verdict → Bool
  | .countMismatch _ _ | .wordMismatch _ _ _ => true
  | _ => false

/-- Whether the number of bytes is a multiple of 8. -/
def wholeWords (bs : List UInt8) : Bool :=
  match bs with
  | [] => true
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => wholeWords rest
  | _ => false
termination_by structural bs

/-- Whether `w` is a NaN other than the canonical NaN, which is the bits of no `Float`. -/
def noncanonical (w : UInt64) : Bool :=
  Wasm.IEEE64.isNaN w && w != Wasm.IEEE64.canonicalNaN

/-- The index, counted from `i`, and the value of the first word of `bs` that is `noncanonical`. -/
def firstNoncanonical (bs : List UInt8) (i : Nat) : Option (Nat × UInt64) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    if noncanonical (wordOf [b0, b1, b2, b3, b4, b5, b6, b7]) then
      some (i, wordOf [b0, b1, b2, b3, b4, b5, b6, b7])
    else firstNoncanonical rest (i + 1)
  | _ => none
termination_by structural bs

/-- Whether `bs` holds eight bytes for each element of `xs` and no others. -/
def sameCount (bs : List UInt8) (xs : List Float) : Bool :=
  match bs, xs with
  | [], [] => true
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, _ :: ys => sameCount rest ys
  | _, _ => false
termination_by structural xs

/-- The first word of `bs`, counted from `i`, that differs from the bits of its element of `xs`. -/
def firstMismatch (bs : List UInt8) (xs : List Float) (i : Nat) : Verdict :=
  match bs, xs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, x :: ys =>
    if wordOf [b0, b1, b2, b3, b4, b5, b6, b7] = x.toBits then firstMismatch rest ys (i + 1)
    else .wordMismatch i (wordOf [b0, b1, b2, b3, b4, b5, b6, b7]) x.toBits
  | _, _ => .agree
termination_by structural xs

/-- Whether `b` is the bytes of `xs`, and the first fault when it is not. -/
def check (b : ByteArray) (xs : Array Float) : Verdict :=
  if wholeWords b.data.toList = false then .partialWord b.size
  else
    match firstNoncanonical b.data.toList 0 with
    | some (i, w) => .noncanonicalNaN i w
    | none =>
      if sameCount b.data.toList xs.toList then firstMismatch b.data.toList xs.toList 0
      else .countMismatch (b.size / 8) xs.size

/-! The words of a list of bytes. -/

private def bytesOf (w : UInt64) : List UInt8 := (List.range 8).map (byteOf w)

private def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap bytesOf

private theorem bytesOf_eq (w : UInt64) :
    bytesOf w = [byteOf w 0, byteOf w 1, byteOf w 2, byteOf w 3, byteOf w 4, byteOf w 5,
      byteOf w 6, byteOf w 7] := rfl

private theorem wordsBytes_nil : wordsBytes [] = [] := rfl

private theorem wordsBytes_cons (w : UInt64) (ws : List UInt64) :
    wordsBytes (w :: ws) = byteOf w 0 :: byteOf w 1 :: byteOf w 2 :: byteOf w 3 :: byteOf w 4 ::
      byteOf w 5 :: byteOf w 6 :: byteOf w 7 :: wordsBytes ws := by
  simp only [wordsBytes, List.flatMap_cons, bytesOf_eq, List.cons_append, List.nil_append]

private theorem wordOf_bytesOf (w : UInt64) : wordOf (bytesOf w) = w := by
  unfold wordOf bytesOf
  rw [foldr_byteOf, UInt64.ofNat_toNat]

private theorem wordOf_byteOf (w : UInt64) :
    wordOf [byteOf w 0, byteOf w 1, byteOf w 2, byteOf w 3, byteOf w 4, byteOf w 5, byteOf w 6,
      byteOf w 7] = w := by
  rw [← bytesOf_eq, wordOf_bytesOf]

private theorem byteOf_wordOf (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) :
    bytesOf (wordOf [c0, c1, c2, c3, c4, c5, c6, c7]) = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  have h0 := c0.toNat_lt
  have h1 := c1.toNat_lt
  have h2 := c2.toNat_lt
  have h3 := c3.toNat_lt
  have h4 := c4.toNat_lt
  have h5 := c5.toNat_lt
  have h6 := c6.toNat_lt
  have h7 := c7.toNat_lt
  have hv : (wordOf [c0, c1, c2, c3, c4, c5, c6, c7]).toNat =
      c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * (c3.toNat + 256 * (c4.toNat +
        256 * (c5.toNat + 256 * (c6.toNat + 256 * (c7.toNat + 256 * 0))))))) := by
    unfold wordOf
    simp only [List.foldr_cons, List.foldr_nil]
    rw [UInt64.toNat_ofNat_of_lt' (by
      rw [show UInt64.size = 18446744073709551616 from rfl]
      simp only [Nat.reducePow] at *
      omega)]
  have hk : ∀ k, k < 8 → (byteOf (wordOf [c0, c1, c2, c3, c4, c5, c6, c7]) k).toNat =
      (wordOf [c0, c1, c2, c3, c4, c5, c6, c7]).toNat / 256 ^ k % 256 :=
    fun k h => byteOf_toNat _ h
  rw [bytesOf_eq]
  simp only [List.cons.injEq, and_true]
  simp only [← UInt8.toNat_inj, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega),
    hk 3 (by omega), hk 4 (by omega), hk 5 (by omega), hk 6 (by omega), hk 7 (by omega), hv,
    Nat.reducePow] at *
  omega

private theorem length_wordsBytes (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [wordsBytes_cons]; simp only [List.length_cons, ih]; omega

private theorem getElem?_wordsBytes : (ws : List UInt64) → {i k : Nat} → (hi : i < ws.length) →
    k < 8 → (wordsBytes ws)[8 * i + k]? = some (byteOf ws[i] k)
  | [], _, _, hi, _ => absurd hi (by simp)
  | w :: ws, i, k, hi, hk => by
    cases i with
    | zero =>
      rw [wordsBytes_cons]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | rfl | omega
    | succ i =>
      rw [wordsBytes_cons, show 8 * (i + 1) + k = (8 * i + k) + 8 by omega]
      simp only [List.getElem?_cons_succ]
      exact getElem?_wordsBytes ws (by simp at hi; omega) hk

/-- The words of whole groups of eight bytes. -/
private def decode (bs : List UInt8) : List UInt64 :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    wordOf [b0, b1, b2, b3, b4, b5, b6, b7] :: decode rest
  | _ => []
termination_by structural bs

private theorem decode_wordsBytes (ws : List UInt64) : decode (wordsBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [wordsBytes_cons, decode, wordOf_byteOf, ih]

private theorem wholeWords_wordsBytes (ws : List UInt64) : wholeWords (wordsBytes ws) = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [wordsBytes_cons, wholeWords, ih]

private theorem wordsBytes_decode (bs : List UInt8) (h : wholeWords bs = true) :
    wordsBytes (decode bs) = bs := by
  induction bs using wholeWords.induct with
  | case1 => rfl
  | case2 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    rw [wholeWords] at h
    have e := byteOf_wordOf b0 b1 b2 b3 b4 b5 b6 b7
    rw [bytesOf_eq] at e
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
    rw [decode, wordsBytes_cons, e0, e1, e2, e3, e4, e5, e6, e7, ih h]
  | case3 bs hnil hcons => simp_all [wholeWords]

private theorem wholeWords_iff (bs : List UInt8) :
    wholeWords bs = true ↔ ∃ ws, bs = wordsBytes ws :=
  ⟨fun h => ⟨decode bs, (wordsBytes_decode bs h).symm⟩,
    fun ⟨ws, h⟩ => h ▸ wholeWords_wordsBytes ws⟩

private theorem wholeWords_eq (bs : List UInt8) : wholeWords bs = (bs.length % 8 == 0) := by
  induction bs using wholeWords.induct with
  | case1 => rfl
  | case2 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    rw [wholeWords, ih]
    simp only [List.length_cons]
    congr 1
    omega
  | case3 bs hnil hcons =>
    rw [wholeWords.eq_3 bs hnil hcons]
    match bs, hnil, hcons with
    | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ | [_, _, _, _], _, _ | [_, _, _, _, _], _, _
    | [_, _, _, _, _, _], _, _ | [_, _, _, _, _, _, _], _, _ => rfl
    | [], h, _ => exact absurd rfl h
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, _, h => exact absurd rfl (h _ _ _ _ _ _ _ _ rest)

/-- Byte `8 i + k` of a byte array whose list is `wordsBytes ws`. -/
private theorem data_getElem! {b : ByteArray} {ws : List UInt64} (h : b.data.toList = wordsBytes ws)
    {i k : Nat} (hi : i < ws.length) (hk : k < 8) : b.data[8 * i + k]! = byteOf ws[i] k := by
  have e := getElem?_wordsBytes ws hi hk
  rw [← h, Array.getElem?_toList] at e
  rw [getElem!_def, e]

private theorem wordAt_eq {b : ByteArray} {ws : List UInt64} (h : b.data.toList = wordsBytes ws)
    {i : Nat} (hi : i < ws.length) : wordAt b i = ws[i] := by
  unfold wordAt
  rw [show ((List.range 8).map fun k => b.data[8 * i + k]!) = bytesOf ws[i] from
    List.map_congr_left fun k hk => data_getElem! h hi (List.mem_range.mp hk)]
  exact wordOf_bytesOf _

private theorem size_eq (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]; rfl

/-- Byte `k` of word `i` of `b` is byte `8 i + k` of `b`. -/
private theorem byteOf_wordAt (b : ByteArray) (i : Nat) {k : Nat} (hk : k < 8) :
    byteOf (wordAt b i) k = b.data[8 * i + k]! := by
  unfold wordAt
  have e : ((List.range 8).map fun k => b.data[8 * i + k]!) =
      [b.data[8 * i + 0]!, b.data[8 * i + 1]!, b.data[8 * i + 2]!, b.data[8 * i + 3]!,
        b.data[8 * i + 4]!, b.data[8 * i + 5]!, b.data[8 * i + 6]!, b.data[8 * i + 7]!] := rfl
  have hbytes := byteOf_wordOf b.data[8 * i + 0]! b.data[8 * i + 1]! b.data[8 * i + 2]!
    b.data[8 * i + 3]! b.data[8 * i + 4]! b.data[8 * i + 5]! b.data[8 * i + 6]!
    b.data[8 * i + 7]!
  rw [e]
  rw [bytesOf_eq] at hbytes
  simp only [List.cons.injEq] at hbytes
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | omega | simp only [hbytes]

/-! The words of `Float`s. -/

/-- The words that are the bits of a `Float`: every word but the NaNs other than the canonical
NaN. -/
theorem exists_toBits_iff (w : UInt64) :
    (∃ x : Float, x.toBits = w) ↔
      (Wasm.IEEE64.isNaN w = true → w = Wasm.IEEE64.canonicalNaN) := by
  constructor
  · rintro ⟨x, rfl⟩ hnan
    have h := LeanExe.ProofKit.F64Bits.toBits_canonical x
    rw [ite_eq_left hnan] at h
    exact h.symm
  · intro h
    refine ⟨Float.ofBits w, ?_⟩
    rw [LeanExe.ProofKit.F64Bits.toBits_ofBits]
    split
    · exact (h ‹_›).symm
    · rfl

private theorem noncanonical_eq_false_iff (w : UInt64) :
    noncanonical w = false ↔ ∃ x : Float, x.toBits = w := by
  rw [exists_toBits_iff]
  unfold noncanonical
  cases Wasm.IEEE64.isNaN w <;> simp

private theorem toBits_ofBits_of {w : UInt64} (h : noncanonical w = false) :
    (Float.ofBits w).toBits = w := by
  obtain ⟨x, hx⟩ := (noncanonical_eq_false_iff w).mp h
  rw [← hx, LeanExe.ProofKit.F64Bits.ofBits_toBits]

/-! The passes of `check` on the bytes of words. -/

private theorem firstNoncanonical_none (ws : List UInt64) (i : Nat) :
    firstNoncanonical (wordsBytes ws) i = none ↔ ∀ w ∈ ws, noncanonical w = false := by
  induction ws generalizing i with
  | nil => simp [wordsBytes_nil, firstNoncanonical]
  | cons w ws ih =>
    rw [wordsBytes_cons, firstNoncanonical, wordOf_byteOf]
    cases hw : noncanonical w
    · simp [ih, hw]
    · simp [hw]

private theorem firstNoncanonical_some (ws : List UInt64) (i j : Nat) (v : UInt64)
    (h : firstNoncanonical (wordsBytes ws) i = some (j, v)) :
    ∃ p, ∃ hp : p < ws.length, j = i + p ∧ ws[p] = v ∧ noncanonical v = true ∧
      ∀ q (hq : q < p), noncanonical (ws[q]'(Nat.lt_trans hq hp)) = false := by
  induction ws generalizing i with
  | nil => simp [wordsBytes_nil, firstNoncanonical] at h
  | cons w ws ih =>
    rw [wordsBytes_cons, firstNoncanonical, wordOf_byteOf] at h
    cases hw : noncanonical w
    · rw [hw] at h
      obtain ⟨p, hp, hj, hv, hn, hq⟩ := ih (i + 1) h
      refine ⟨p + 1, by simp; omega, by omega, hv, hn, ?_⟩
      intro q hq'
      cases q with
      | zero => exact hw
      | succ q => exact hq q (by omega)
    · rw [hw] at h
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by omega, rfl, hw, fun q hq => absurd hq (by omega)⟩

private theorem sameCount_wordsBytes (ws : List UInt64) (xs : List Float) :
    sameCount (wordsBytes ws) xs = (ws.length == xs.length) := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rw [wordsBytes_cons]; rfl
    | cons x xs => rw [wordsBytes_cons, sameCount, ih]; simp

private theorem firstMismatch_cases (ws : List UInt64) (xs : List Float) (i : Nat) :
    firstMismatch (wordsBytes ws) xs i = .agree ∨
      ∃ j f e, firstMismatch (wordsBytes ws) xs i = .wordMismatch j f e := by
  induction ws generalizing xs i with
  | nil => left; cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => left; rw [wordsBytes_cons]; rfl
    | cons x xs =>
      rw [wordsBytes_cons, firstMismatch, wordOf_byteOf]
      split
      · exact ih xs (i + 1)
      · exact Or.inr ⟨_, _, _, rfl⟩

private theorem firstMismatch_agree (ws : List UInt64) (xs : List Float) (i : Nat)
    (hl : ws.length = xs.length) :
    firstMismatch (wordsBytes ws) xs i = .agree ↔ ws = xs.map Float.toBits := by
  induction ws generalizing xs i with
  | nil => cases xs <;> simp_all [wordsBytes_nil, firstMismatch]
  | cons w ws ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [wordsBytes_cons, firstMismatch, wordOf_byteOf]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hw : w = x.toBits
      · rw [ite_eq_left hw, ih xs (i + 1) hl]; simp [hw]
      · rw [ite_eq_right hw]; simp [hw]

private theorem firstMismatch_wordMismatch (ws : List UInt64) (xs : List Float) (i j : Nat)
    (f e : UInt64) (hl : ws.length = xs.length)
    (h : firstMismatch (wordsBytes ws) xs i = .wordMismatch j f e) :
    ∃ p, ∃ hp : p < xs.length, j = i + p ∧ ws[p]'(hl ▸ hp) = f ∧ e = xs[p].toBits ∧ f ≠ e ∧
      ∀ q (hq : q < p), ws[q]'(by omega) = (xs[q]'(Nat.lt_trans hq hp)).toBits := by
  induction ws generalizing xs i with
  | nil => cases xs <;> simp_all [wordsBytes_nil, firstMismatch]
  | cons w ws ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [wordsBytes_cons, firstMismatch, wordOf_byteOf] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hw : w = x.toBits
      · rw [ite_eq_left hw] at h
        obtain ⟨p, hp, hj, hf, he, hne, hq⟩ := ih xs (i + 1) hl h
        refine ⟨p + 1, by simp; omega, by omega, hf, he, hne, ?_⟩
        intro q hq'
        cases q with
        | zero => exact hw
        | succ q => exact hq q (by omega)
      · rw [ite_eq_right hw] at h
        simp only [Verdict.wordMismatch.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, by simp, by omega, rfl, rfl, hw, fun q hq => absurd hq (by omega)⟩

/-! The relation as bytes of words. -/

private theorem encodes_iff_toList (b : ByteArray) (xs : Array Float) :
    Encodes b xs ↔ b.data.toList = wordsBytes (xs.toList.map Float.toBits) := by
  have key : (List.range (8 * xs.size)).map (byteAt (xs.map Float.toBits)) =
      wordsBytes (xs.toList.map Float.toBits) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8 * xs.size
    · have hi : j / 8 < (xs.toList.map Float.toBits).length := by simp; omega
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        show j = 8 * (j / 8) + j % 8 by omega, getElem?_wordsBytes _ hi (Nat.mod_lt _ (by omega))]
      congr 1
      simp only [byteAt, byteOf, List.getElem_map, Array.getElem_toList]
      rw [show (8 * (j / 8) + j % 8) / 8 = j / 8 by omega,
        show (8 * (j / 8) + j % 8) % 8 = j % 8 by omega, getElem!_pos _ _ (by simp; omega)]
      simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none
        (by rw [length_wordsBytes]; simp; omega)]
  unfold Encodes Library.Bytes.bytes
  constructor
  · intro h
    rw [h]
    simpa using key
  · intro h
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [h]
    simpa using key.symm

/-! The theorems of the relation and the check. -/

/-- `Encodes b xs` is the exact size and every byte at its little-endian position in the bits of
its element. -/
theorem encodes_iff (b : ByteArray) (xs : Array Float) :
    Encodes b xs ↔
      b.size = 8 * xs.size ∧
      ∀ (i : Nat) (hi : i < xs.size) (k : Nat), k < 8 →
        b.data[8 * i + k]? = some (Library.Bytes.byteOf xs[i].toBits k) := by
  rw [encodes_iff_toList]
  constructor
  · intro h
    refine ⟨by rw [size_eq, h, length_wordsBytes]; simp, fun i hi k hk => ?_⟩
    rw [← Array.getElem?_toList, h, getElem?_wordsBytes _ (by simpa using hi) hk]
    simp
  · rintro ⟨hs, hb⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8 * xs.size
    · have hi : j / 8 < xs.size := by omega
      rw [show j = 8 * (j / 8) + j % 8 by omega, Array.getElem?_toList,
        hb _ hi _ (Nat.mod_lt _ (by omega)),
        getElem?_wordsBytes _ (by simpa using hi) (Nat.mod_lt _ (by omega))]
      simp
    · rw [List.getElem?_eq_none (by rw [← size_eq]; omega), List.getElem?_eq_none
        (by rw [length_wordsBytes]; simp; omega)]

/-- The check in the case of whole words. -/
private theorem check_of_words {b : ByteArray} {xs : Array Float} {ws : List UInt64}
    (h : b.data.toList = wordsBytes ws) :
    check b xs =
      match firstNoncanonical (wordsBytes ws) 0 with
      | some (i, w) => .noncanonicalNaN i w
      | none =>
        if ws.length = xs.size then firstMismatch (wordsBytes ws) xs.toList 0
        else .countMismatch (b.size / 8) xs.size := by
  unfold check
  rw [h, wholeWords_wordsBytes, sameCount_wordsBytes]
  simp only [Bool.true_eq_false, ite_false, Array.length_toList, beq_iff_eq]

/-- The check agrees exactly when `b` is the bytes of `xs`. -/
theorem check_eq_agree_iff (b : ByteArray) (xs : Array Float) :
    check b xs = .agree ↔ Encodes b xs := by
  rw [encodes_iff_toList]
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws, hws]
    constructor
    · intro hc
      split at hc
      · exact absurd hc (by simp)
      · split at hc
        · rename_i hl
          rw [firstMismatch_agree ws xs.toList 0 (by simpa using hl)] at hc
          rw [hc]
        · exact absurd hc (by simp)
    · intro he
      have hws' : ws = xs.toList.map Float.toBits := by
        rw [← decode_wordsBytes ws, he, decode_wordsBytes]
      have hn : firstNoncanonical (wordsBytes ws) 0 = none := by
        rw [firstNoncanonical_none]
        intro w hw
        rw [hws'] at hw
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
        exact (noncanonical_eq_false_iff _).mpr ⟨x, rfl⟩
      have hl : ws.length = xs.size := by rw [hws']; simp
      simp only [hn, hl, ite_true]
      exact (firstMismatch_agree ws xs.toList 0 (by simpa using hl)).mpr hws'
  · constructor
    · intro hc
      unfold check at hc
      rw [ite_eq_left (by simpa using hw)] at hc
      exact absurd hc (by simp)
    · intro he
      exact absurd ((wholeWords_iff _).mpr ⟨_, he⟩) hw

/-- No array of floats has bytes `b` exactly when a word of `b` is partial or noncanonical. -/
private theorem exists_encodes_iff (b : ByteArray) :
    (∃ ys : Array Float, Encodes b ys) ↔
      wholeWords b.data.toList = true ∧ firstNoncanonical b.data.toList 0 = none := by
  constructor
  · rintro ⟨ys, hy⟩
    rw [encodes_iff_toList] at hy
    rw [hy, wholeWords_wordsBytes, firstNoncanonical_none]
    refine ⟨rfl, fun w hw => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
    exact (noncanonical_eq_false_iff _).mpr ⟨x, rfl⟩
  · rintro ⟨hw, hn⟩
    obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [hws, firstNoncanonical_none] at hn
    refine ⟨(ws.map Float.ofBits).toArray, ?_⟩
    rw [encodes_iff_toList, hws]
    congr 1
    simp only [List.map_map]
    conv_lhs => rw [← List.map_id ws]
    apply List.map_congr_left
    intro w hw'
    exact (toBits_ofBits_of (hn w hw')).symm

/-- The check reports malformed bytes exactly when no array of floats has them. -/
theorem malformed_iff (b : ByteArray) (xs : Array Float) :
    (check b xs).malformed = true ↔ ∀ ys : Array Float, ¬ Encodes b ys := by
  rw [← not_exists, exists_encodes_iff]
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws, ← hws]
    cases hn : firstNoncanonical b.data.toList 0 with
    | some p => obtain ⟨i, w⟩ := p; simp [Verdict.malformed, hw]
    | none =>
      simp only [hw, true_and, not_true_eq_false, iff_false]
      split
      · rcases firstMismatch_cases ws xs.toList 0 with h | ⟨j, f, e, h⟩ <;>
          simp [hws, h, Verdict.malformed]
      · simp [Verdict.malformed]
  · unfold check
    rw [ite_eq_left (by simpa using hw)]
    simp [Verdict.malformed, hw]

/-- The check reports different bytes exactly when they are the bytes of an array of floats other
than `xs`. -/
theorem differs_iff (b : ByteArray) (xs : Array Float) :
    (check b xs).differs = true ↔ (∃ ys : Array Float, Encodes b ys) ∧ ¬ Encodes b xs := by
  rw [← check_eq_agree_iff]
  have hm := malformed_iff b xs
  rw [← not_exists] at hm
  cases hc : check b xs <;> simp_all [Verdict.malformed, Verdict.differs]

/-- A size that is not a multiple of 8 is reported first. -/
theorem check_of_size {b : ByteArray} (xs : Array Float) (h : b.size % 8 ≠ 0) :
    check b xs = .partialWord b.size := by
  unfold check
  rw [ite_eq_left]
  rw [wholeWords_eq, ← size_eq]
  simpa using h

/-- A partial word is reported with the size of `b`. -/
theorem check_partialWord {b : ByteArray} {xs : Array Float} {n : Nat}
    (h : check b xs = .partialWord n) : n = b.size ∧ b.size % 8 ≠ 0 := by
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws] at h
    split at h
    · simp at h
    · split at h
      · rcases firstMismatch_cases ws xs.toList 0 with h' | ⟨j, f, e, h'⟩ <;>
          simp [h'] at h
      · simp at h
  · unfold check at h
    rw [ite_eq_left (by simpa using hw)] at h
    simp only [Verdict.partialWord.injEq] at h
    refine ⟨h.symm, ?_⟩
    rw [wholeWords_eq, ← size_eq] at hw
    simpa using hw

/-- The first word that is the bits of no float, after whole words only. -/
theorem check_noncanonicalNaN {b : ByteArray} {xs : Array Float} {i : Nat} {w : UInt64}
    (h : check b xs = .noncanonicalNaN i w) :
    b.size % 8 = 0 ∧ i < b.size / 8 ∧ wordAt b i = w ∧ Wasm.IEEE64.isNaN w = true ∧
      w ≠ Wasm.IEEE64.canonicalNaN ∧
      ∀ j < i, Wasm.IEEE64.isNaN (wordAt b j) = true → wordAt b j = Wasm.IEEE64.canonicalNaN := by
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws] at h
    have hsize : b.size = 8 * ws.length := by rw [size_eq, hws, length_wordsBytes]
    split at h
    · rename_i i' w' hn
      simp only [Verdict.noncanonicalNaN.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p, hp, hj, hv, hnc, hq⟩ := firstNoncanonical_some ws 0 i' w' hn
      subst hj
      simp only [Nat.zero_add] at *
      have hnc' := hnc
      unfold noncanonical at hnc'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnc'
      refine ⟨by omega, by omega, by rw [wordAt_eq hws hp, hv], hnc'.1, hnc'.2, ?_⟩
      intro j hj hnan
      have hj' : j < ws.length := by omega
      rw [wordAt_eq hws hj'] at hnan ⊢
      have := hq j hj
      unfold noncanonical at this
      simp only [hnan, Bool.true_and, bne_eq_false_iff_eq] at this
      exact this
    · split at h
      · rcases firstMismatch_cases ws xs.toList 0 with h' | ⟨j, f, e, h'⟩ <;>
          simp [h'] at h
      · simp at h
  · unfold check at h
    rw [ite_eq_left (by simpa using hw)] at h
    simp at h

/-- A number of words other than the number of elements. -/
theorem check_countMismatch {b : ByteArray} {xs : Array Float} {m n : Nat}
    (h : check b xs = .countMismatch m n) : b.size = 8 * m ∧ n = xs.size ∧ m ≠ n := by
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws] at h
    have hsize : b.size = 8 * ws.length := by rw [size_eq, hws, length_wordsBytes]
    split at h
    · simp at h
    · split at h
      · rcases firstMismatch_cases ws xs.toList 0 with h' | ⟨j, f, e, h'⟩ <;>
          simp [h'] at h
      · rename_i hl
        simp only [Verdict.countMismatch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, rfl, by omega⟩
  · unfold check at h
    rw [ite_eq_left (by simpa using hw)] at h
    simp at h

/-- The first word that differs from the bits of its element, after the same number of words. -/
theorem check_wordMismatch {b : ByteArray} {xs : Array Float} {i : Nat}
    {found expected : UInt64} (h : check b xs = .wordMismatch i found expected) :
    b.size = 8 * xs.size ∧
      ∃ hi : i < xs.size, wordAt b i = found ∧ expected = xs[i].toBits ∧ found ≠ expected ∧
        ∀ (j : Nat) (hj : j < i), wordAt b j = (xs[j]'(Nat.lt_trans hj hi)).toBits := by
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    rw [check_of_words hws] at h
    have hsize : b.size = 8 * ws.length := by rw [size_eq, hws, length_wordsBytes]
    split at h
    · simp at h
    · split at h
      · rename_i hl
        obtain ⟨p, hp, hj, hf, he, hne, hq⟩ :=
          firstMismatch_wordMismatch ws xs.toList 0 i found expected (by simpa using hl) h
        subst hj
        have hlen : xs.toList.length = xs.size := Array.length_toList
        simp only [Nat.zero_add] at *
        refine ⟨by omega, by omega, by rw [wordAt_eq hws (by omega), hf], by simpa using he, hne, ?_⟩
        intro j hj
        rw [wordAt_eq hws (by omega), hq j hj]
        simp
      · simp at h
  · unfold check at h
    rw [ite_eq_left (by simpa using hw)] at h
    simp at h

/-- Word `i` of the bytes of `xs` is the bits of `xs[i]`. -/
theorem Encodes.wordAt_eq {b : ByteArray} {xs : Array Float} (h : Encodes b xs) {i : Nat}
    (hi : i < xs.size) : wordAt b i = xs[i].toBits := by
  rw [encodes_iff_toList] at h
  rw [Binary64Array.wordAt_eq h (by simpa using hi)]
  simp

/-- `Encodes b xs` is the exact size and every word. -/
theorem encodes_iff_words (b : ByteArray) (xs : Array Float) :
    Encodes b xs ↔
      b.size = 8 * xs.size ∧ ∀ (i : Nat) (hi : i < xs.size), wordAt b i = xs[i].toBits := by
  constructor
  · intro h
    exact ⟨((encodes_iff b xs).mp h).1, fun i hi => h.wordAt_eq hi⟩
  · rintro ⟨hs, hw⟩
    rw [encodes_iff]
    refine ⟨hs, fun i hi k hk => ?_⟩
    have hlt : 8 * i + k < b.data.size := by
      have : b.data.size = b.size := rfl
      omega
    rw [← hw i hi, byteOf_wordAt b i hk, Array.getElem?_eq_getElem hlt,
      getElem!_pos b.data _ hlt]

private theorem exists_encodes_iff_words (b : ByteArray) :
    (∃ ys : Array Float, Encodes b ys) ↔
      b.size % 8 = 0 ∧ ∀ i < b.size / 8, noncanonical (wordAt b i) = false := by
  rw [exists_encodes_iff]
  by_cases hw : wholeWords b.data.toList = true
  · obtain ⟨ws, hws⟩ := (wholeWords_iff _).mp hw
    have hsize : b.size = 8 * ws.length := by rw [size_eq, hws, length_wordsBytes]
    rw [hws, firstNoncanonical_none]
    constructor
    · rintro ⟨-, hn⟩
      refine ⟨by omega, fun i hi => ?_⟩
      rw [wordAt_eq hws (by omega)]
      exact hn _ (List.getElem_mem _)
    · rintro ⟨-, hn⟩
      refine ⟨wholeWords_wordsBytes ws, fun w hw' => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
      have := hn i (by omega)
      rwa [wordAt_eq hws hi] at this
  · have hs : b.size % 8 ≠ 0 := by
      rw [wholeWords_eq, ← size_eq] at hw
      simpa using hw
    simp [hw, hs]

/-- Malformed bytes: a partial word, or a whole word that is a NaN other than the canonical NaN. -/
theorem malformed_iff_words (b : ByteArray) (xs : Array Float) :
    (check b xs).malformed = true ↔
      b.size % 8 ≠ 0 ∨
        ∃ i < b.size / 8, Wasm.IEEE64.isNaN (wordAt b i) = true ∧
          wordAt b i ≠ Wasm.IEEE64.canonicalNaN := by
  have key : ∀ w, noncanonical w = false ↔
      ¬ (Wasm.IEEE64.isNaN w = true ∧ w ≠ Wasm.IEEE64.canonicalNaN) := by
    intro w
    unfold noncanonical
    cases Wasm.IEEE64.isNaN w <;> simp
  rw [malformed_iff, ← not_exists, exists_encodes_iff_words]
  simp only [key]
  constructor
  · intro h
    by_cases hs : b.size % 8 = 0
    · right
      by_contra hc
      exact h ⟨hs, fun i hi hn => hc ⟨i, hi, hn⟩⟩
    · left
      exact hs
  · rintro (hs | ⟨i, hi, hn⟩) ⟨hs', hall⟩
    · exact hs hs'
    · exact hall i hi hn

/-- Different bytes: whole words that are the bits of floats, with a number of words other than
`xs.size` or a word other than the bits of its element. -/
theorem differs_iff_words (b : ByteArray) (xs : Array Float) :
    (check b xs).differs = true ↔
      b.size % 8 = 0 ∧
        (∀ i < b.size / 8, Wasm.IEEE64.isNaN (wordAt b i) = true →
          wordAt b i = Wasm.IEEE64.canonicalNaN) ∧
        (b.size / 8 ≠ xs.size ∨ ∃ (i : Nat) (hi : i < xs.size), wordAt b i ≠ xs[i].toBits) := by
  have key : ∀ w, noncanonical w = false ↔
      (Wasm.IEEE64.isNaN w = true → w = Wasm.IEEE64.canonicalNaN) := by
    intro w
    unfold noncanonical
    cases Wasm.IEEE64.isNaN w <;> simp
  rw [differs_iff, exists_encodes_iff_words, encodes_iff_words]
  simp only [key]
  constructor
  · rintro ⟨⟨hs, hn⟩, hne⟩
    refine ⟨hs, hn, ?_⟩
    by_cases hc : b.size / 8 = xs.size
    · right
      by_contra hall
      push Not at hall
      exact hne ⟨by omega, hall⟩
    · left
      exact hc
  · rintro ⟨hs, hn, hd⟩
    refine ⟨⟨hs, hn⟩, ?_⟩
    rintro ⟨hsize, hall⟩
    rcases hd with hd | ⟨i, hi, hd⟩
    · omega
    · exact hd (hall i hi)

/-- `Encodes b xs` decided by `check`. -/
instance (b : ByteArray) (xs : Array Float) : Decidable (Encodes b xs) :=
  decidable_of_iff _ (check_eq_agree_iff b xs)

/-! Memory that holds the bytes. -/

private theorem write64_bytes (m : Wasm.Mem) (a : UInt32) (w : UInt64) {k : Nat} (hk : k < 8) :
    (m.write64 a w).bytes (a.toNat + k) = byteOf w k := by
  have e : ∀ s : Nat, s < 8 → ((w >>> UInt64.ofNat (8 * s)) &&& 0xFF).toUInt8 = byteOf w s := by
    intro s hs
    apply UInt8.toNat_inj.mp
    rw [byteOf_toNat w hs, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h8 : (UInt64.ofNat (8 * s)).toNat % 64 = 8 * s := by
      rw [UInt64.toNat_ofNat_of_lt' (by rw [show UInt64.size = 18446744073709551616 from rfl]; omega)]
      omega
    rw [h8, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * s) = 256 ^ s by rw [Nat.pow_mul]]
    rw [show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [← e k hk]
  unfold Wasm.Mem.write64
  dsimp only
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [UInt64.shiftRight_zero]
  all_goals first | omega | simp

/-- Eight bytes of memory that hold bytes `8 i` to `8 i + 7` of `b` read as word `i` of `b`. -/
theorem read64_eq_wordAt {b : ByteArray} {i : Nat} {m : Wasm.Mem} {a : UInt32}
    (hm : ∀ k < 8, m.bytes (a.toNat + k) = b.data[8 * i + k]!) : m.read64 a = wordAt b i := by
  rw [LeanExe.ProofKit.Memory.read64_congr a (m2 := m.write64 a (wordAt b i)) fun k hk => by
    rw [hm k hk, ← byteOf_wordAt b i hk, write64_bytes m a _ hk],
    LeanExe.ProofKit.Memory.read64_write64]

/-- Eight bytes of memory that hold the bytes of element `i` of `xs` read as its bits. -/
theorem Encodes.read64_eq {b : ByteArray} {xs : Array Float} (h : Encodes b xs) {i : Nat}
    (hi : i < xs.size) {m : Wasm.Mem} {a : UInt32}
    (hm : ∀ k < 8, m.bytes (a.toNat + k) = b.data[8 * i + k]!) :
    m.read64 a = xs[i].toBits := by
  rw [read64_eq_wordAt hm, h.wordAt_eq hi]

end Library.Bytes.Binary64Array
