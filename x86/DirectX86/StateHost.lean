module

public import DirectX86.StateModule
public import DirectX86.HostReply

@[expose] public section

namespace LeanExe.X86.StateModule
open Wasm Wasm.SmallStep Execution

def twice : HostFn Unit where
  params := [.i64]
  results := [.i64]
  invoke st args :=
    match args with
    | [.i64 a] => .Return [.i64 (a*2)] st
    | _ => .Trap st "argument"

def fail : HostFn Unit where
  invoke st _ := .Trap st "fail"

def bitPair : HostFn Unit where
  params := [.i32]
  results := [.i32, .f32]
  invoke st _ := .Return [.f32 0x3f800000, .i32 0x00112233] st

def host : Host Unit where
  env := {funcs := [twice, fail, bitPair]}
  world _ _ := True
  admits _ := True
  privateByte _ := False
  failure _ := 33
  nonzero _ := by decide

theorem stateless : host.stateless sample := by
  intro i d atD
  have bound := (List.getElem?_eq_some_iff.mp atD).1
  change i < 3 at bound
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals cases atD
  · refine ⟨twice, rfl, ?_⟩
    rintro st (_|⟨v, vs⟩) types
    · contradiction
    change hasType v .i64 ∧ typed vs [] at types
    have nil := List.eq_nil_of_length_eq_zero types.2.length
    subst vs
    cases v <;> try exact False.elim types.1
    exact ⟨⟨trivial, trivial⟩, rfl⟩
  · exact ⟨fail, rfl, fun _ _ _ => rfl⟩
  · exact ⟨bitPair, rfl, fun _ _ _ => ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩

theorem stable {X : _root_.X86.Demo.Setting} : host.stable X :=
  fun _ _ _ _ _ _ _ => trivial

#print axioms stateless

end LeanExe.X86.StateModule
