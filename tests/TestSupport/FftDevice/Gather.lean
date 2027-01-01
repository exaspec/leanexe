module

public import TestSupport.FftDevice.Index

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix.Gather

open LeanExe.PTX

def pack (a b : Nat) := UInt64.ofNat (a + b * 2^32)

theorem unpack {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    pack a b &&& 4294967295 = UInt64.ofNat a ∧
    Shift.apply .shr (pack a b) 32 = UInt64.ofNat b := by
  have size : UInt64.size = 2^64 := rfl
  have eq : (pack a b).toNat = a + b * 2^32 := UInt64.toNat_ofNat_of_lt' (by omega)
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, eq, UInt64.toNat_ofNat_of_lt' (by omega)]
    change (a + b * 2^32) &&& (2^32 - 1) = a
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · change pack a b >>> (32 : UInt64) = UInt64.ofNat b
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, eq,
      UInt64.toNat_ofNat_of_lt' (by omega), show (32 : UInt64).toNat % 64 = 32 from rfl]
    omega

def pair (m g : Nat) := pack (Exact.bitrev m (2*g)) (Exact.bitrev m (2*g+1))

def indices (m : Nat) := Array.ofFn fun g : Fin (2^m/2) => pair m g.val

@[simp] theorem indices_size (m : Nat) : (indices m).size = 2^m/2 := by simp [indices]

theorem entry {m g : Nat} (h : g < 2^m/2) : (indices m)[g]? = some (pair m g) := by
  simp [indices, h]

def lookup : List Stmt :=
  [inst (.bin64 .mulLo 5 4 (.imm 8)), inst (.bin64 .add 6 2 (.reg 5)), inst (.ld 7 6 0),
   inst (.bin64 .and 8 7 (.imm 4294967295)), inst (.shift .shr 9 7 (.imm 32))]

def addresses : List Stmt :=
  [inst (.bin64 .mulLo 10 8 (.imm 16)), inst (.bin64 .mulLo 11 9 (.imm 16)),
   inst (.bin64 .mulLo 12 4 (.imm 32)), inst (.bin64 .add 13 12 (.imm 16)),
   inst (.bin64 .add 16 0 (.reg 10)), inst (.bin64 .add 17 0 (.reg 11)),
   inst (.mov64 18 (.reg 1)), inst (.bin64 .add 19 3 (.reg 12)), inst (.bin64 .add 20 3 (.reg 13))]

def prepare := paramCode 0 4 ++ indexCode ++ lookup ++ addresses ++ loadPair ++ compute

def kernel : LeanExe.PTX.Module := ⟨3, 3, 37, 0, 0, prepare ++ savePair⟩

set_option maxRecDepth 10000 in
theorem wf : kernel.WF := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide +kernel⟩
  simp [kernel, prepare, paramCode, List.range_succ, indexCode, lookup, addresses, loadPair,
    compute, savePair, Stmt.ListWF, Stmt.WF, inst, Instr.WF, Src64.WF, Src32.WF]

#print axioms unpack
#print axioms wf

end Library.Numerics.Fourier.Fft.Radix.Gather
