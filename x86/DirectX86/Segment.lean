module

public import DirectX86.Interval
public import DirectX86.PlainList

/-! Simultaneous composition for Wasm, the stack compiler and Rattle.
The compiler and interpreter rules permit arbitrary continuations. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

structure Context where
  m : Wasm.Module
  f : Frame
  base : Nat
  n : Nat
  params : List Wasm.Value
  locals : List Wasm.Value

structure Point where
  types : Stack
  values : List Wasm.Value
  words : Words

def Point.source (a : Point) (c : Context) : Wasm.Locals :=
  ⟨c.params, c.locals, a.values⟩

def extend (b : Builder) (bytes : List UInt8) (peak : Nat) : Builder :=
  {b with
    slots := max b.slots peak
    code := bytes.foldl ByteArray.push b.code}

structure Segment (c : Context) (a b : Point) (p : Wasm.Program)
    (bytes : List UInt8) (peak steps : Nat) : Prop where
  simple : ∀ i ∈ p, straight i = true
  compile : ∀ (builder : Builder) (rest : Wasm.Program),
    (plainList c.m c.f c.base a.types (p ++ rest)).run builder =
    (plainList c.m c.f c.base b.types rest).run (extend builder bytes peak)
  wasm : ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α) (rest : Wasm.Program),
    Wasm.exec (fuel+1) c.m st (a.source c) (p ++ rest) env =
    Wasm.exec (fuel+1) c.m st (b.source c) rest env
  native : Interval c.n a.words b.words bytes steps

variable {c : Context} {a b d : Point} {p q : Wasm.Program}
  {one two : List UInt8} {peak peak' steps count : Nat}

theorem Segment.append (h : Segment c a b p one peak steps) (g : Segment c b d q two peak' count) :
    Segment c a d (p ++ q) (one ++ two) (max peak peak') (steps + count) := by
  refine ⟨?_, ?_, ?_, h.native.append g.native⟩
  · intro i mem
    exact (List.mem_append.mp mem).elim (h.simple i) (g.simple i)
  · intro builder rest
    rw [List.append_assoc, h.compile, g.compile]
    simp only [extend, Nat.max_assoc, List.foldl_append]
  · intro α fuel st env rest
    rw [List.append_assoc, h.wasm, g.wasm]

theorem Segment.lower (h : Segment c a b p one peak steps) (base : c.base = a.types.length)
    (depth : Nat) (targets : List Target) (builder : Builder) :
    (Native.sequence c.m c.f (depth+1) targets a.types p).run builder =
      .ok (some b.types, extend builder one peak) := by
  rw [sequence_plain _ _ _ _ _ _ h.simple, ← base]
  have run := h.compile builder []
  rw [List.append_nil] at run
  rw [run, plainList]
  rfl

theorem Segment.exec (h : Segment c a b p one peak steps)
    {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α) :
    Wasm.exec (fuel+1) c.m st (a.source c) p env = .Fallthrough st (b.source c) := by
  have run := h.wasm fuel st env []
  rw [List.append_nil] at run
  rw [run, Wasm.exec]

#print axioms Segment.append
#print axioms Segment.lower
#print axioms Segment.exec

end LeanExe.X86.Slot
