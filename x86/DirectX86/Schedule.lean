module

public import DirectX86.Streams

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open LeanExe.Wasi

def allowance (n : Nat) := min (n+1) 0x7ffff000

theorem allowance_pos (n : Nat) : 0 < allowance n := by unfold allowance; omega

theorem unsigned (n : Nat) (small : n ≤ 0x7ffff000) :
    (Bits.ofNat 64 n).msb = false ∧ (Bits.ofNat 64 n).toNat = n ∧
    Linux.isErrno (Bits.ofNat 64 n) = false := by
  have eq : (Bits.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, eq, ?_⟩
  · change BitVec.msb (Bits.ofNat 64 n) = false
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    change 2 * (Bits.ofNat 64 n).toNat < 2^64
    rw [eq]; omega
  · unfold Linux.isErrno
    rw [eq]
    apply Bool.eq_false_iff.mpr
    intro le
    have h : 2^64 - 4095 ≤ n := Nat.le_of_ble_eq_true le
    omega

def success (op : Operation) (retries n : Nat) (data : List UInt8)
    (small : n ≤ 0x7ffff000) (bound : n ≤ op.requested)
    (size : data.length = if op.number = 0 then n else 0) : Answer op :=
  let h := unsigned n small
  have moves : moved (Bits.ofNat 64 n) = n := by simp [moved, h.1, h.2.1]
  ⟨retries, Bits.ofNat 64 n, data,
    fun eq => absurd (eq ▸ h.1 : (-4 : U64).msb = false) (by decide),
    h.2.2.trans h.1.symm, by rw [moves]; exact bound, by rw [moves]; exact size⟩

structure Schedule where
  read : Log → Nat
  write : Log → Nat
  retries : Log → Operation → Nat

def Schedule.system (s : Schedule) (input : List UInt8) : System where
  answer log op :=
    match op with
    | .read cap =>
      let bytes := (remaining input log).take (min cap.toNat (allowance (s.read log)))
      success (.read cap) (s.retries log (.read cap)) bytes.length bytes
        (by simp only [bytes, List.length_take, allowance]; omega)
        (by simp only [bytes, List.length_take, Operation.requested]; omega) rfl
    | .write out bs =>
      success (.write out bs) (s.retries log (.write out bs))
        (min bs.data.size (allowance (s.write log))) []
        (by unfold allowance; omega) (Nat.min_le_left ..) rfl

theorem Schedule.reliable (s : Schedule) (input : List UInt8) :
    Reliable (s.system input) input (fun _ => 0) := by
  constructor
  · intro log
    let n := min (UInt64.toNat 4096) (allowance (s.read log))
    let bs := (remaining input log).take n
    have small : bs.length ≤ 0x7ffff000 := by
      simp only [bs, n, allowance, List.length_take]; omega
    refine ⟨?_, ?_, ?_⟩
    · change (errorOf (Bits.ofNat 64 bs.length)).toUInt64 = 0
      simp [errorOf, (unsigned _ small).1]
    · change bs = (remaining input log).take bs.length
      simp [bs]
    · change bs.length = 0 → _
      have positive : 0 < n := Nat.lt_min.mpr ⟨by decide, allowance_pos _⟩
      simp only [bs, List.length_take]
      intro zero
      exact List.length_eq_zero_iff.mp (by omega)
  · intro log bs positive
    let n := min bs.data.size (allowance (s.write log))
    have small : n ≤ 0x7ffff000 := by unfold n allowance; omega
    obtain ⟨sign, eq, _⟩ := unsigned _ small
    constructor
    · change (errorOf (Bits.ofNat 64 n)).toUInt64 = 0
      simp [errorOf, sign]
    · intro zero
      have eq' := ((s.system input).answer log (.write .stdout bs)).count_eq
      rw [zero] at eq'
      change 0 = moved (Bits.ofNat 64 n) at eq'
      simp [moved, sign, eq] at eq'
      exact False.elim ((Nat.ne_of_lt (Nat.lt_min.mpr ⟨positive, allowance_pos _⟩)) eq')

#print axioms Schedule.reliable

end LeanExe.X86.StaticSum
