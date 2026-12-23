module

public import LeanExe.Encoding.RoundTrip
public import DirectX86.HostReply

@[expose] public section

namespace LeanExe.X86.Tick
open Wasm Wasm.SmallStep Execution

def cycleCode (last : Wasm.Instruction) : Program :=
  [.globalGet 0, .call 0, .globalSet 0, last]

def repeatLoop : Wasm.Instruction := .loop 0 0 (cycleCode (.br 0)) [] []

def sample : Module :=
  let types : List FuncType := [⟨[.i64],[.i64]⟩, ⟨[],[]⟩]
  { types, gcTypes := types.map fun t => { comp := .func t }
    imports := [⟨"test", "tick", [.i64], [.i64]⟩]
    funcs := [{typeIdx := some 1, body := cycleCode (.call 1)},
              {typeIdx := some 1, body := [repeatLoop]}]
    exports := [⟨"recur", 1⟩, ⟨"repeat", 2⟩]
    globals := [{init := .i64 0, declaredType := some .i64, sourceInit := some [.constI64 0]}] }

def tick : HostFn Unit where
  params := [.i64]
  results := [.i64]
  invoke st args :=
    match args with
    | [.i64 a] => .Return [.i64 (a+1)] st
    | _ => .Trap st "argument"

def host : Host Unit where
  env := {funcs := [tick]}
  world _ _ := True
  admits _ := True
  privateByte _ := False
  failure _ := 1
  nonzero _ := by decide

theorem stateless : host.stateless sample := by
  rintro (_|i) d atD
  · cases atD
    refine ⟨tick, rfl, ?_⟩
    rintro st (_|⟨v, vs⟩) types
    · contradiction
    change hasType v .i64 ∧ typed vs [] at types
    have nil := List.eq_nil_of_length_eq_zero types.2.length
    subst vs
    cases v <;> try exact False.elim types.1
    exact ⟨⟨trivial, trivial⟩, rfl⟩
  · cases atD

theorem stable {X : _root_.X86.Demo.Setting} : host.stable X :=
  fun _ _ _ _ _ _ _ => trivial

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def checked {α : Type} (e : Except String α) (ok : e.toOption.isSome) : α :=
  e.toOption.get ok

theorem success {α : Type} (e : Except String α) (ok : e.toOption.isSome) : e = .ok (checked e ok) := by
  cases e with
  | ok b => rfl
  | error e => contradiction

def wasm := checked (Encoding.encode sample) (by decide +kernel)

theorem encoded : Encoding.encode sample = .ok wasm := success _ _

theorem decoded : Encoding.decode wasm = .ok sample := by
  apply Encoding.decode_encode _ _ _ encoded
  intro f mem
  simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl <;> exact Nat.zero_le _

#print axioms decoded

end LeanExe.X86.Tick
