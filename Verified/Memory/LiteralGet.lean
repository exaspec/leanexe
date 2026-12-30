module

public import Verified.Bytes.Get
public import Verified.Bytes.LiteralPool

@[expose] public section

/-! A read from a known byte range. The unsigned test is on the full index, before
the conversion to a memory32 address. No object header or heap ownership is needed. -/

namespace Verified.Memory

open Wasm LeanExe.Pipeline LeanExe.ProofKit

def directGet (root length : UInt64) (indexSlot : Nat) : Program :=
  [.localGet indexSlot, .constI64 length, .ltUI64,
   .iff 0 1
     [.constI64 root, .localGet indexSlot, .addI64, .wrapI64, .load8U 0, .extendUI32]
     [.constI64 0] [] [.i64]]

/-- The continuation receives one word and the original store, including the
allocator globals. The address range can be static or a view into a larger object. -/
theorem wp_directGet {m : Module} {host : HostEnv Unit} {store : Store Unit}
    {s : Locals} {root length index : UInt64} {bytes : LeanExe.Bytes}
    {indexSlot : Nat} {rest : Program} {Q : Assertion Unit}
    (h : Verified.Bytes.At store.mem root bytes)
    (hLength : length.toNat = bytes.data.size)
    (hIndex : s.get indexSlot = some (.i64 index))
    (hNext : wp m rest Q store { s with values := .i64 (bytes.get index) :: s.values } host) :
    wp m (directGet root length indexSlot ++ rest) Q store s host := by
  simp only [directGet, List.cons_append, List.nil_append, wp_localGet_cons,
    hIndex, wp_constI64_cons, wp_ltUI64_cons, wp_iff_control_types]
  refine wp_iff_cons rfl ?_
  by_cases hi : index < length
  · have hiNat : index.toNat < bytes.data.size := by
      rw [← hLength]
      exact UInt64.lt_iff_toNat_lt.mp hi
    have hMemory : ¬ store.mem.pages * 65536 < (root + index).toUInt32.toNat + 1 := by
      rw [h.index_address index hiNat]
      have := h.memory
      omega
    have hExtend (value : UInt8) : UInt64.ofNat value.toUInt32.toNat = value.toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (by have := value.toNat_lt; omega)
    have hValue : UInt64.ofNat
        ((store.mem.read8 (root + index).toUInt32).toUInt32.toNat) = bytes.get index := by
      rw [hExtend, h.read8 index hiNat]
      simp only [LeanExe.Bytes.get, dite_eq_left hiNat]
    have hOne : (1 : UInt32) ≠ 0 := by decide
    simp only [hi, ite_true]
    rw [ite_eq_left hOne]
    simp only [wp_constI64_cons, wp_localGet_cons, Locals.get_values, hIndex, wp_addI64_cons,
      wp_wrapI64_cons, wrap_toUInt32, wp_load8U_cons, UInt32.toNat_zero, Nat.add_zero,
      UInt32.add_zero]
    rw [ite_eq_right hMemory]
    simp only [wp_extendUI32_cons, hValue]
    simpa using hNext
  · have hNot : ¬ index.toNat < bytes.data.size := by
      simpa only [UInt64.lt_iff_toNat_lt, hLength] using hi
    have hGet : bytes.get index = 0 :=
      LeanExe.Bytes.get_eq_zero bytes index (Nat.le_of_not_lt hNot)
    simpa [hi, wp_simp, hGet] using hNext

/-- The literal need not be the first one, and tables may precede the pool. -/
theorem wp_literalGet {m : Module} {host : HostEnv Unit} {store : Store Unit}
    {s : Locals} {pool : Verified.Bytes.LiteralPool} {bytes : Verified.Bytes.Literal}
    {offset indexSlot : Nat} {index : UInt64} {rest : Program} {Q : Assertion Unit}
    (hPool : pool.Valid store.mem)
    (hOffset : Verified.Bytes.literalOffset pool.values bytes = some offset)
    (hIndex : s.get indexSlot = some (.i64 index))
    (hNext : wp m rest Q store
      { s with values := .i64 (bytes.value.get index) :: s.values } host) :
    wp m (directGet (UInt64.ofNat (pool.base + offset)) (UInt64.ofNat bytes.length) indexSlot ++
      rest) Q store s host := by
  have hAt := hPool.literal hOffset
  refine wp_directGet hAt ?_ hIndex hNext
  have hSize : bytes.value.data.size = bytes.length := by
    simp [Verified.Bytes.Literal.value, ByteArray.size]
  have := hAt.address
  rw [hSize, UInt64.toNat_ofNat_of_lt' (by change bytes.length < 2 ^ 64; omega)]

end Verified.Memory
