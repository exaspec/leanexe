module

public import DirectX86.Writes

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch

def putBytes (v : MachineView) (p : Nat) (bs : List Byte) : MachineView :=
  { v with mem := v.kernel.space.store v.mem p bs }

variable {X : Setting} {v : MachineView} {a p : Nat} {xs ys bs : List Byte}

theorem mapped.put (h : mapped X v a xs) (apart : v.kernel.space.Apart)
    (len : ys.length = xs.length) : mapped X (putBytes v a ys) a ys := by
  intro k ok
  have set := (h k ok).store (bytes := ys) (h .write (.inr rfl)) apart (Nat.le_of_eq len)
  rw [len, List.drop_length, List.append_nil] at set
  exact set

theorem mapped.keep (h : mapped X v a xs) (apart : v.kernel.space.Apart)
    (sep : a + xs.length ≤ p ∨ p + ys.length ≤ a) :
    mapped X (putBytes v p ys) a xs :=
  fun k ok => (h k ok).store_outside apart sep

theorem mapped.slice (h : mapped X v a (xs ++ ys)) :
    mapped X v a xs ∧ mapped X v (a + xs.length) ys :=
  ⟨fun k ok => (h k ok).left, fun k ok => by simpa using (h k ok).drop xs.length⟩

theorem mapped.append (first : mapped X v a xs) (last : mapped X v (a + xs.length) ys) :
    mapped X v a (xs ++ ys) :=
  fun k ok => (first k ok).append (last k ok)

theorem mapped.of_bytes
    (each : ∀ i b, bs[i]? = some b → mapped X v (a+i) [b]) : mapped X v a bs := by
  intro k ok
  constructor
  intro i b found
  exact (each i b found k ok).head

theorem mapped.atByte (h : mapped X v a bs) {i : Nat} {b} (found : bs[i]? = some b) :
    mapped X v (a+i) [b] := by
  intro k ok
  obtain ⟨ptr, located, same, perm⟩ := (h k ok).byte i b found
  exact .cons located same perm .nil

theorem Writes.put {P : Nat → Prop} (apart : v.kernel.space.Apart)
    (sub : ∀ i, a ≤ i → i < a + bs.length → P i) :
    Writes X P v (putBytes v a bs) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k start bytes held clear
  constructor
  intro i b found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have disj := clear (start+i) ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩
  obtain ⟨ptr, located, same, perm⟩ := held.byte i b found
  have single : PointsTo v.kernel.space X.footprint v.mem k (start+i) [b] :=
    .cons located same perm .nil
  refine (single.store_outside (more := bs) (start := a) apart ?_).head
  change start+i+1 ≤ a ∨ a + bs.length ≤ start+i
  by_cases below : start+i < a
  · omega
  · have := mt (sub (start+i) (by omega)) disj
    omega

#print axioms mapped.put
#print axioms Writes.put

end LeanExe.X86.Execution
