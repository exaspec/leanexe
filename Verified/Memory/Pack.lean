module

public import Verified.Memory.Close
public import Verified.Memory.Optimize

@[expose] public section

/-! A Wasm peephole for a counted sum of a cyclic byte literal. Check the
entire entry, including its register assignments, before changing it. A
successful rewrite replaces the temporary buffer by a word constant. -/

namespace Verified.Memory

open Wasm

namespace Pack

/-- The surrounding instructions are unchanged. Locals 1, 2 and 3 hold
the limit, loop index and accumulator. The hole must produce one word. -/
def sumBody (readByte : Program) : Program :=
  [.localGet 0, .localSet 1, .constI64 0, .localSet 3, .constI64 0, .localSet 2,
   .block 0 0 [.loop 0 0
     ([.localGet 2, .localGet 1, .geUI64, .br_if 1,
       .constI64 1, .eqzI64, .br_if 1, .localGet 3] ++ readByte ++
      [.addI64, .localSet 3, .localGet 2, .constI64 1, .addI64, .localSet 2, .br 0])],
   .localGet 3]

def function (index scratch : Nat) (readByte : Program) : Wasm.Function :=
  let slots := 3 + scratch
  { params := [.i64], results := [.i64], typeIdx := some index
    locals := List.replicate slots .i64 ++ List.replicate (slots + 1) .f64 ++
      List.replicate (slots + 1) .f32
    body := sumBody readByte }

def residue (length scratch : Nat) : Program :=
  [.localGet 2, .constI64 (UInt64.ofNat length)] ++ BinOp.rem.code scratch

/-- Match the materialization and the *last* use, including release.
The input operand stack contains the previous accumulator. -/
def before (index base : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  function index 6
    (Bytes.literalCode (UInt64.ofNat base) bytes 6 ++ [.localSet 5, .localSet 4] ++
     residue bytes.length 6 ++ [.localSet 6] ++ Bytes.getCode 4 5 6 ++ [.localGet 4, .call 1])

def word (bytes : Bytes.Literal) : UInt64 :=
  bytes.foldr (fun b w => (w <<< 8) ||| b.toUInt64) 0

private theorem byte_high (b : UInt8) (j : Nat) (h : 8 ≤ j) : b.toNat.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide : 0 < 2) h))

private theorem word_bit (bs : Bytes.Literal) (i j : Nat)
    (hi : i < bs.length) (small : i < 8) (hj : j < 8) :
    (word bs).toNat.testBit (i * 8 + j) = bs[i].toNat.testBit j := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b tail ih =>
    change (((word tail <<< 8) ||| b.toUInt64).toNat.testBit (i * 8 + j)) = _
    have lt : i * 8 + j < 64 := by omega
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.testBit_or, Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and,
      Nat.testBit_shiftLeft]
    change ((decide (i * 8 + j ≥ 8) && (word tail).toNat.testBit (i * 8 + j - 8)) ||
      b.toNat.testBit (i * 8 + j)) = _
    cases i with
    | zero => simp [Nat.not_le.mpr hj]
    | succ i =>
      have ge : (i + 1) * 8 + j ≥ 8 := by omega
      rw [decide_eq_true ge, Bool.true_and, byte_high _ _ ge, Bool.or_false,
        show (i + 1) * 8 + j - 8 = i * 8 + j by omega]
      exact ih i (by simpa using hi) (by omega)

/-- A cyclic read from any nonempty literal of at most eight bytes. -/
theorem read_mod (bs : Bytes.Literal) (lo : 1 ≤ bs.length) (hi : bs.length ≤ 8)
    (i : UInt64) :
    bs.value.get (i % UInt64.ofNat bs.length) =
      ((word bs >>> ((i % UInt64.ofNat bs.length) * 8)) &&& 255) := by
  let k := i % UInt64.ofNat bs.length
  have valid : k.toNat < bs.length := by
    unfold k
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by change bs.length < 2 ^ 64; omega)]
    exact Nat.mod_lt _ lo
  have shift : (k * 8).toNat % 64 = k.toNat * 8 := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 by rfl]
    omega
  have inBounds : k.toNat < bs.value.data.size := by
    simpa [Bytes.Literal.value, ByteArray.size] using valid
  unfold LeanExe.Bytes.get
  rw [dite_eq_left inBounds, ByteArray.getElem_eq_getElem_data]
  have ha : k.toNat < bs.toArray.size := by simpa using valid
  change (bs.toArray[k.toNat]'ha).toUInt64 = ((word bs >>> (k * 8)) &&& 255)
  rw [List.getElem_toArray, ← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt64.toNat_and,
    UInt64.toNat_shiftRight, shift]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : UInt64).toNat = 2^8 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 8
  · rw [decide_eq_true hj, Bool.and_true, word_bit bs k.toNat j valid (by omega) hj]
  · rw [decide_eq_false hj, Bool.and_false, byte_high _ _ (by omega)]

/-- Equality of the source and target calculations, including word overflow. -/
theorem loop_eq (bs : Bytes.Literal) (lo : 1 ≤ bs.length) (hi : bs.length ≤ 8) :
    (fun count => LeanExe.loop count 0 fun index acc =>
      acc + ((word bs >>> ((index % UInt64.ofNat bs.length) * 8)) &&& 255)) =
    (fun count => LeanExe.loop count 0 fun index acc =>
      acc + bs.value.get (index % UInt64.ofNat bs.length)) := by
  simp only [read_mod bs lo hi]

/-- A nonempty literal of at most eight bytes fits in one word. The
remainder bounds the bit shift by 56. Two scratch locals hold the division
operands. There is no residual pointer, load or call. -/
def after (index : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  function index 2
    ([.constI64 (word bytes)] ++ residue bytes.length 4 ++
     [.constI64 8, .mulI64, .shrUI64, .constI64 255, .andI64])

/-- Extract hints only. The full comparison below checks every byte. -/
private def hints (body : Program) : Except String (Nat × Nat) := do
  let [.block _ _ [.loop _ _ inner _ _] _ _, .localGet _] := body.drop 6
    | throw "expected counted loop"
  let .constI64 root :: .localSet _ :: .constI64 length :: _ := inner.drop 8
    | throw "expected a literal in the loop"
  unless 0 < length.toNat ∧ length.toNat ≤ 8 do
    throw "expected a literal of one to eight bytes"
  return (root.toNat, length.toNat)

end Pack

/-- Structural contract of the first pass. Retain the source match, the
checked pool slice and the exact edit. This makes no claim of equal fuel,
allocator counters or final stores. A value theorem for the edited body is
separate, as in the proof for the Literals example. -/
def PackedEntry (name : String) (m target : Module) : Prop :=
  ∃ (index base : Nat) (bytes : Bytes.Literal), exportIndex m name = .ok index ∧ 2 ≤ index ∧ Runtime m ∧
    1 ≤ bytes.length ∧ bytes.length ≤ 8 ∧ staticBytes m base bytes.length = .ok bytes ∧
    m.funcs[index]? = some (Pack.before index base bytes) ∧
    target = { m with funcs := m.funcs.set index (Pack.after index bytes) }

/-- Leave all exports and indices in place. A later pass can choose which
functions to keep. Require LeanExe's protected data and value interface. -/
def packBody (name : String) : LeanExe.Optimization.Pass (PackedEntry name) where
  apply m := do
    match resolved : exportIndex m name with
    | .error message => throw message
    | .ok index =>
      if user : 2 ≤ index then
        let rt ← checkRuntime m
        let some f := m.funcs[index]? | throw "missing function"
        let (base, length) ← Pack.hints f.body
        match stored : staticBytes m base length with
        | .error message => throw message
        | .ok bytes =>
          if size : 1 ≤ bytes.length ∧ bytes.length ≤ 8 ∧ bytes.length = length then
            let same ← requireFunction m index (Pack.before index base bytes)
            let out := { m with funcs := m.funcs.set index (Pack.after index bytes) }
            return ⟨out, index, base, bytes, resolved, user, rt.down, size.1, size.2.1,
              by rw [size.2.2]; exact stored, same.down, rfl⟩
          else throw "invalid packed literal size"
      else throw "expected a user function"

/-- The default file command packs the body and extracts just this entry. -/
def packLoop (m : Module) (name : String) : Except String Module :=
  ((packBody name).followedBy (closePass name)).run m

theorem packLoop_stages {m target : Module} {name : String}
    (ok : packLoop m name = .ok target) :
    ∃ mid, PackedEntry name m mid ∧ ClosedEntry name mid target :=
  ((packBody name).followedBy (closePass name)).sound ok

end Verified.Memory
