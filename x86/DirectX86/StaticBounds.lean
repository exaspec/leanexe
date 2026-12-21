module

public import Demos.RunningSum.Correct
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace LeanExe.X86.StaticSum
open Demos Demos.RunningSum

variable {L K : Nat} {lines : List (Array UInt64)}

theorem line_bound {line : Array UInt64} (valid : ValidLine line) (fits : line.size ≤ L)
    (small : L < UInt64.size) : (lineInteger line).natAbs ≤ 10^L-1 := by
  have size := Nat.lt_of_le_of_lt fits small
  have ok := parse_valid line size ((parse_valid_iff line size).mpr valid)
  have digits : integerDigitCount (lineInteger line) ≤ L := by
    rw [← parse_value line size, decimal_digitCount _ ok]
    exact Nat.le_trans (parse_digits_size_le line size) fits
  exact Nat.le_sub_one_of_lt ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mp digits)

theorem sum_bound (valid : ∀ line ∈ lines, ValidLine line)
    (sizes : ∀ line ∈ lines, line.size ≤ L) (small : L < UInt64.size) :
    (lines.map lineInteger).sum.natAbs ≤ lines.length * (10^L-1) := by
  induction lines with
  | nil => simp
  | cons line lines ih =>
    have head := line_bound (valid _ List.mem_cons_self) (sizes _ List.mem_cons_self) small
    have tail := ih (fun l h => valid l (List.mem_cons_of_mem _ h))
      (fun l h => sizes l (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le ..) (by omega)

theorem total_digits (valid : ∀ line ∈ lines, ValidLine line)
    (sizes : ∀ line ∈ lines, line.size ≤ L) (small : L < UInt64.size)
    (count : lines.length ≤ 10^K) :
    integerDigitCount (lines.map lineInteger).sum ≤ L+K := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
  rw [Nat.add_comm, Nat.pow_add]
  have le := Nat.le_trans (sum_bound valid sizes small) (Nat.mul_le_mul_right _ count)
  exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (Nat.pow_pos (by decide)))

theorem limits_prefix {D : Nat} {total : Int}
    (sizes : ∀ line ∈ lines, line.size ≤ L)
    (digits : ∀ prior, prior <+: lines → (∀ line ∈ prior, ValidLine line) →
      integerDigitCount (total + (prior.map lineInteger).sum) ≤ D) :
    LimitsFrom L D total lines := by
  induction lines generalizing total with
  | nil => trivial
  | cons l ls ih =>
    refine ⟨sizes _ List.mem_cons_self, fun ok => ?_⟩
    have next (prior) (pre : prior <+: ls) (valid : ∀ line ∈ prior, ValidLine line) :
        integerDigitCount (total + lineInteger l + (prior.map lineInteger).sum) ≤ D := by
      rw [Int.add_assoc, ← List.sum_cons, ← List.map_cons]
      exact digits _ (List.cons_prefix_cons.mpr ⟨rfl, pre⟩) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|mem
        · exact ok
        · exact valid _ mem)
    exact ⟨by simpa using next [] List.nil_prefix (by simp),
      ih (fun a ha => sizes a (List.mem_cons_of_mem _ ha)) next⟩

theorem line_limits {input : List UInt64}
    (sizes : ∀ line ∈ StreamFold.Model.lines input, line.size ≤ L)
    (count : (StreamFold.Model.lines input).length ≤ 10^K)
    (small : L+K+3 < UInt64.size) : InputBounds input ∧ InputLimits L (L+K) input := by
  have digits (prior) (pre : prior <+: StreamFold.Model.lines input)
      (valid : ∀ line ∈ prior, ValidLine line) :
      integerDigitCount (0 + (prior.map lineInteger).sum) ≤ L+K := by
    rw [Int.zero_add]
    exact total_digits valid (fun l hl => sizes l (pre.subset hl)) (by omega)
      (Nat.le_trans pre.length_le count)
  refine ⟨⟨?_, ?_⟩, limits_prefix sizes digits⟩
  · intro l hl
    have := sizes l hl
    omega
  · intro prior hp hv
    have := digits prior hp hv
    omega

theorem split_bounds (pending : Array UInt64) (bytes : List UInt64) :
    (StreamFold.Model.linesFrom pending bytes).length ≤ bytes.length+1 ∧
    ∀ line ∈ StreamFold.Model.linesFrom pending bytes, line.size ≤ pending.size + bytes.length := by
  induction bytes generalizing pending with
  | nil =>
    rw [StreamFold.Model.linesFrom]
    split <;> simp
  | cons b bs ih =>
    rw [StreamFold.Model.linesFrom]
    split
    · obtain ⟨count, sizes⟩ := ih #[]
      refine ⟨Nat.succ_le_succ count, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl|mem
      · exact Nat.le_add_right ..
      have := sizes l mem
      simp only [Array.size_empty, List.length_cons] at this ⊢
      omega
    · obtain ⟨count, sizes⟩ := ih (pending.push b)
      refine ⟨Nat.le_succ_of_le count, ?_⟩
      intro l hl
      have := sizes l hl
      rw [Array.size_push] at this
      rw [List.length_cons]
      omega

def lineLimit : Nat := 9758825

theorem stream_limits {input : List UInt8} (count : input.length < 10^20)
    (sizes : ∀ line ∈ StreamFold.Model.lines (input.map UInt8.toUInt64), line.size ≤ lineLimit) :
    InputBounds (input.map UInt8.toUInt64) ∧
    InputLimits lineLimit (lineLimit+20) (input.map UInt8.toUInt64) ∧
    4104 + limitMemory lineLimit (lineLimit+20) ≤ 65536 * 65535 := by
  have n := (split_bounds #[] (input.map UInt8.toUInt64)).1
  rw [List.length_map] at n
  obtain ⟨safe, limits⟩ := line_limits (K := 20) sizes (Nat.le_trans n count) (by decide)
  exact ⟨safe, limits, by decide⟩

theorem byte_limits {input : List UInt8} (small : input.length ≤ lineLimit) :
    input.length < 10^20 ∧
    ∀ line ∈ StreamFold.Model.lines (input.map UInt8.toUInt64), line.size ≤ lineLimit := by
  refine ⟨Nat.lt_of_le_of_lt small (by decide), ?_⟩
  intro line member
  have le := (split_bounds #[] (input.map UInt8.toUInt64)).2 line member
  simpa using Nat.le_trans le (by simpa using small)

#print axioms stream_limits
#print axioms byte_limits
#print axioms line_limits
#print axioms split_bounds

end LeanExe.X86.StaticSum
