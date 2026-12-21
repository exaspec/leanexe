module

public import DirectX86.DefinitionRange
public import DirectX86.ElfText

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}

def resultCopy (f : Frame) : Build Unit := do
  if !f.results.isEmpty then
    let _ ← slot (f.locals.length + f.results.length - 1)
    if f.results.length == 1 then
      raw (resultBytes f.locals.length)
    else
      raw ([0x4c,0x89,0xef, 0x48,0x8d,0xb4,0x24] ++ word (8*f.locals.length) ++
        [0xb9] ++ word f.results.length ++ [0xf3,0x48,0xa5])

def outbound (f : Frame) : Build Unit := do
  mark f.returned
  resultCopy f
  raw [0x31,0xc0]
  jump f.exit
  mark f.bounds
  fault f 2
  mark f.division
  fault f 3
  mark f.exit

def reserve (slots : Nat) := slots / 2 * 16 + 8

def release (f : Frame) (n : Nat) : Build Unit := do
  let size := reserve (← get).slots
  patch f.reservePos size
  let amount := size + 24 + 8 * n
  patch f.budgetPos amount
  raw (restoreBytes amount size)

theorem leave_eq (f : Frame) (n : Nat) :
    leave f n = (outbound f >>= fun _ => release f n) := by
  by_cases emp : (!f.results.isEmpty) = true <;>
    by_cases single : (f.results.length == 1) = true <;>
    simp only [leave, outbound, release, reserve, restoreBytes, resultCopy, bind_assoc,
      emp, single, Bool.false_eq_true, ↓reduceIte, pure_bind]

namespace Stays

theorem copy_t (f : Frame) : Stays body (resultCopy f) := by
  unfold resultCopy
  range_steps

theorem outbound_t (f : Frame) : Stays body (outbound f) := by
  unfold outbound
  with_reducible (repeat' first | apply copy_t | apply fault_t | span_step | intro)

end Stays

theorem restore_size {charge other : Nat} (small : p < 2^31) (tiny : q < 2^31)
    (h : restoreBytes charge p = restoreBytes other q) : p = q := by
  have w := congrArg (fun l : List UInt8 => (l.drop 12).take 4) h
  exact Object.le_injective (width := 4) (by omega) (by omega) w

theorem reserve_slots (k : Nat) : 8*k ≤ reserve k := by
  unfold reserve
  omega

theorem release_info (run : (release f n).run a = .ok ((),b))
    (past : Complete a) (suffix : Suffix whole b z im) :
    Suffix (ending f) a z im ∧
    b.code.size = a.code.size + 21 ∧ reserve a.slots < 2^31 ∧
    Slice im a.code.size (restoreBytes (reserve a.slots + 24 + 8*n) (reserve a.slots)) := by
  unfold release at run
  obtain ⟨_, _, read, run⟩ := build_bind run
  cases read
  obtain ⟨_, first, r, run⟩ := build_bind run
  obtain ⟨_, next, t, emit⟩ := build_bind run
  have edits := (Stays.field (f := f) (.inl rfl) r).trans (Stays.field (.inr rfl) t)
  have later := (suffix.relax (w := ending f) fun _ _ => trivial).before (Stays.raw_t _ emit)
  obtain ⟨room, small, eq⟩ := frame_write r
  obtain ⟨ok, _, same⟩ := frame_write t
  have size : next.code.size = a.code.size := by
    rw [same, placed_size _ _ _ ok, eq, placed_size _ _ _ room]
  obtain ⟨bytes, bound⟩ := suffix.raw (edits.complete past) (fun _ _ => trivial) emit
  rw [size] at bound bytes
  exact ⟨later.before edits, bound, small, bytes⟩

#print axioms leave_eq
#print axioms release_info
#print axioms restore_size

end LeanExe.X86.Native.Interval
