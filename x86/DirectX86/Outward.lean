module

public import DirectX86.Madd
public import DirectX86.TypedLoop

@[expose] public section

namespace LeanExe.X86.Outward
open LeanExe.X86.Native LeanExe.X86.Slot Wasm

def outer := {Madd.fn with params := [.i64], body := [.localGet 0, .call 1]}
def middle := {outer with body := [.localGet 0, .wrapI64, .localGet 0, .call 2, .extendUI32]}
def leaf := {Madd.fn with
  params := [.i32, .i64], results := [.i32], typeIdx := some 1,
  body := [.localGet 0, .localGet 1, .wrapI64, .add]}

def base : Module :=
  let types := [FuncType.mk outer.params outer.results, FuncType.mk leaf.params leaf.results]
  { funcs := [outer, middle, leaf], types,
    gcTypes := types.map fun t => {comp := .func t}, exports := [⟨"twice", 0⟩] }

def body (tail : Program) : Function :=
  {leaf with body := [.block 0 1 [.const 73,
    .block 0 0 ([.localGet 0, .localGet 1, .call 2] ++ tail) [] []] [] [.i32]]}

def exampleOf (tail : Program) : Module :=
  {base with funcs := [outer, middle, leaf, body tail]}

def conditional : Program := [.localGet 0, .br_if 1, .localSet 0]

def source := exampleOf conditional
def fn := body conditional

def answer (a : UInt32) (b : UInt64) : UInt32 :=
  if a = 0 then 73 else a + low32 b

private theorem called {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α)
    (a : UInt32) (b : UInt64) (rest : List Value) :
    run (fuel+1) source 2 st (.i64 b :: .i32 a :: rest) host =
      .Success (.i32 (a + low32 b) :: rest) st := by
  rw [Control.run_def (f := leaf) (by rfl) (by rfl)]
  have done : Wasm.exec (fuel+1) source st (leaf.toLocals [.i32 a, .i64 b]) leaf.body host =
      .Fallthrough st ⟨[.i32 a, .i64 b], [], [.i32 (a + low32 b)]⟩ := by
    change Wasm.exec _ _ _ ⟨[.i32 a, .i64 b], [], []⟩
      [.localGet 0, .localGet 1, .wrapI64, .add] _ = _
    rw [UInt32.add_comm]
    simp only [Wasm.exec, execOne.eq_def, Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero]
    rfl
  rw [show Control.inputs leaf (.i64 b :: .i32 a :: rest) =
    leaf.toLocals [.i32 a, .i64 b] by rfl, done]
  rfl

theorem eval (args : Words) :
    Typed.Source source 3 fn args (.i32 (answer (low32 (args 0)) (args 1))) 3 := by
  intro α fuel st host rest
  rw [Control.run_def (f := fn) (by rfl) (by rfl)]
  let a := low32 (args 0)
  let b := args 1
  change Control.finish source host _ fn (.i64 b :: .i32 a :: rest)
    (Wasm.exec (fuel+4) source st ⟨[.i32 a, .i64 b], [], []⟩
      [.block 0 1 [.const 73, .block 0 0 [.localGet 0, .localGet 1, .call 2, .localGet 0,
        .br_if 1, .localSet 0] [] []] [] [.i32]] host) =
    .Success (.i32 (answer a b) :: rest) st
  by_cases h : a = 0
  · simp [Wasm.exec, execOne.eq_def, Locals.get, Locals.set?, h, called, answer]
    rfl
  · simp [Wasm.exec, execOne.eq_def, Locals.get, h, called, answer]
    rfl

theorem returned {im : Image} {e : Link.Disk} {pos : Nat}
    (image : compile source = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (ok : Typed.loops source im 3 fn = true) :
    ∃ entry, im.entries[3]? = some entry ∧ ∀ args : Words,
      Link.Delivers source im e pos 3 fn entry args
        (answer (low32 (args 0)) (args 1)).toUInt64 := by
  obtain ⟨entry, found, _, execute⟩ := Typed.loops_ok image same (by rfl) ok
  refine ⟨entry, found, fun args => ?_⟩
  have sourceRun := eval args 0 (source.initialStore : Store Unit) {} []
  rw [List.append_nil] at sourceRun
  intro X a v base count sp bp low p q balance caller scratch
  exact execute (args := args) (v := .i32 (answer (low32 (args 0)) (args 1))) trivial sourceRun

#print axioms eval
#print axioms returned

end LeanExe.X86.Outward
