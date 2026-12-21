module

public import DirectX86.MappedStore
public import DirectX86.Regions

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch

variable {X : Setting} {v w : MachineView} {a : Nat} {ws : List U64} {r d : Region}

theorem mapped.words (ready : mapped X v a (ws.flatMap Bits.toBytes)) {i : Nat} {x}
    (found : ws[i]? = some x) : word X v (a+8*i) x := by
  induction ws generalizing i a with
  | nil => simp at found
  | cons w ws ih =>
    rw [List.flatMap_cons] at ready
    cases i with
    | zero =>
      cases found
      exact (mapped.slice ready).1
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (8*i), ← Nat.add_assoc]
      exact ih (mapped.slice ready).2 found

theorem word_bytes_length (ws : List U64) : (ws.flatMap Bits.toBytes).length = 8*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

def Available (X : Setting) (v : MachineView) (r : Region) :=
  ∃ bs, bs.length = r.size ∧ mapped X v r.base bs

theorem Writes.region (h : Writes X r.contains v w) (sep : d.apart r)
    {bs : List Byte} (len : bs.length = d.size) (old : mapped X v d.base bs) :
    mapped X w d.base bs := by
  intro k access
  apply h.keep (old k access)
  rw [len]
  exact fun _ inside => sep.exclude inside

theorem Available.put (a : Available X v r) (apart : v.kernel.space.Apart)
    (len : 8*ws.length = r.size) :
    Writes X r.contains v (putBytes v r.base (ws.flatMap Bits.toBytes)) ∧
      mapped X (putBytes v r.base (ws.flatMap Bits.toBytes)) r.base (ws.flatMap Bits.toBytes) := by
  obtain ⟨bs, size, held⟩ := a
  refine ⟨Writes.put apart ?_, held.put apart ((word_bytes_length ws).trans (len.trans size.symm))⟩
  rw [word_bytes_length, len]
  exact fun _ lo hi => ⟨lo, hi⟩

theorem Available.keep (a : Available X v d) (h : Writes X r.contains v w) (sep : d.apart r) :
    Available X w d := by
  obtain ⟨bs, len, old⟩ := a
  exact ⟨bs, len, h.region sep len old⟩

end LeanExe.X86.Execution
