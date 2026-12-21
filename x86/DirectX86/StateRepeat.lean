module

public import DirectX86.StateCalls

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StateModule
open Execution Dispatch Native

def nullSite (s : Site) := { s with vector := 0, count := 0 }

def reenter (s : Site) (off : Nat) (x y : Machine) : Machine :=
  let a := ((y.a.set .rsp (x.a.gpr.get .rsp)).set .rdi s.instancePtr.base).set .rsi s.vector
  { y with a := { a with rip := pc s.code off } }

variable {α : Type} {im : Native.Image} {X : Setting} {s : Site} {st : Wasm.Store α}
    {x y : Machine} {h : Host α} {old delta : UInt64} {rest : List Wasm.Value} {err add : Nat}

theorem preserveInput
    (placed : Placed s sample im) (count : s.count = 1) (away : PrivateDisjoint h s.args)
    (arg : word X x.v s.vector.toNat delta.toBitVec)
    (caller : Kept sample X (nullSite s) h x.v y.v) :
    word X y.v s.vector.toNat delta.toBitVec := by
  have size : (⟨s.vector.toNat, 8⟩ : Region) = s.args := by simp [Site.args, count]
  intro k ok
  apply caller (arg k ok)
  · change PrivateDisjoint h ⟨s.vector.toNat, 8⟩
    rw [size]
    exact away
  · intro r mem
    change Region.apart ⟨s.vector.toNat, 8⟩ r
    rw [size]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (placed.stack (by simp)).symm
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr (.inl rfl)
    · exact placed.args mem

theorem prepareAgain
    (start : Start sample im X (nullSite s) h 15 (counter st old rest) [] x)
    (placed : Placed s sample im) (count : s.count = 1) (away : PrivateDisjoint h s.args)
    (arg : word X x.v s.vector.toNat delta.toBitVec)
    (ret : Returned sample im X (nullSite s) h x (counter st 77 rest) 1 [] y)
    (saved : word X y.v (s.stackTop-8) s.returnTo) :
    Start sample im X s h 6 (counter st 77 rest) [.i64 delta] (reenter s add x y) := by
  have held := preserveInput (x := x) (y := y) placed count away arg ret.caller
  have room : 0 < s.count := by omega
  refine ⟨⟨placed, ret.apart, start.1.policy, start.1.cpu, ret.installed, ?_, ret.direction,
    ?_, ?_, saved, ret.frame, ?_, ?_, ?_, ret.memory⟩, ret.rounding, ret.world, start.2.2.2.1, ?_⟩
  · simpa [nullSite, reenter, IntRegs.set, Table.get_set] using start.1.rsp
  · simp [reenter, IntRegs.set, Table.get_set]
  · simp [reenter, IntRegs.set, Table.get_set]
  · exact ⟨⟨[.i64], [.i64]⟩, rfl, ⟨trivial, trivial⟩, room⟩
  · have bound : s.vector.toNat + 8*s.count < 2^47 := placed.low s.args (by simp [Site.regions])
    refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    intro i val get
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst val
      exact ⟨delta.toBitVec, rfl, held _ (.inl rfl)⟩
    | succ => simp at get
  · intro i lt
    have : i = 0 := by omega
    subst i
    exact ⟨_, held⟩
  · intro r mem
    simp only [Site.regions, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | mem
    · exact start.2.2.2.2 _ (.head _)
    · exact start.2.2.2.2 _ (.tail _ (.head _))
    · exact away
    · exact start.2.2.2.2 _ (.tail _ (.tail _ (.tail _ mem)))

def touchResult (s : Site) (im : Native.Image) (X : Setting) (h : Host α) (x : Machine)
    (st : Wasm.Store α) (rest : List Wasm.Value) (delta : UInt64) :=
  if 48 ≤ s.budget.toNat then
    Returned sample im X s h x (counter st (delta+77) rest) 0 [.i64 (delta+77)]
  else Returned sample im X s h x (counter st 77 rest) 4 []

theorem Entries.repeatCall (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X (nullSite s) h 15 (counter st old rest) [] x)
    (rip : x.a.rip = pc s.code err) (enough : 32 ≤ s.budget.toNat)
    (space : min s.budget.toNat 48 ≤ s.stackBytes)
    (placed : Placed s sample im) (count : s.count = 1) (away : PrivateDisjoint h s.args)
    (arg : word X x.v s.vector.toNat delta.toBitVec) :
    Runs X (callback sample im X (nullSite s) h) (fun y =>
      Returned sample im X (nullSite s) h x (counter st 77 rest) 1 [] y ∧
      Runs X (callback sample im X s h) (touchResult s im X h (reenter s add x y) st rest delta)
        [] (reenter s add x y)) [] x := by
  refine Runs.bind (xs := []) (ys := []) (e.trap stable start rip enough (by change 32 ≤ s.stackBytes; omega)) ?_
  rintro y ⟨ret, saved⟩
  have second := prepareAgain (add := add) start placed count away arg ret saved
  refine .done ⟨ret, ?_⟩
  unfold touchResult
  split
  next ok => exact e.touch stable second rfl ok (by omega)
  next short =>
    rw [← e.touchCharge] at short
    exact stack_failure (i := 3) (x := reenter s add x y) e.built touch_decl
      (second.atEntry e.touchAt rfl) second.2.1 second.2.2.1 (Nat.lt_of_not_ge short)

#print axioms prepareAgain
#print axioms Entries.repeatCall

end LeanExe.X86.StateModule
