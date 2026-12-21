module

public import DirectX86.SegmentOps

/-! Segments which also change the parameters and local variables.
The same updated words are visible to the following Wasm instructions
and the next native interval. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

def Context.update (c : Context) (ps ls : List Wasm.Value) : Context :=
  {c with params := ps, locals := ls}

structure Flow (c : Context) (a b : Point) (ps ls : List Wasm.Value)
    (p : Wasm.Program) (bytes : List UInt8) (peak steps : Nat) : Prop where
  simple : ∀ i ∈ p, straight i = true
  compile : ∀ (builder : Builder) (rest : Wasm.Program),
    (plainList c.m c.f c.base a.types (p ++ rest)).run builder =
    (plainList c.m c.f c.base b.types rest).run (extend builder bytes peak)
  wasm : ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α) (rest : Wasm.Program),
    Wasm.exec (fuel+1) c.m st (a.source c) (p ++ rest) env =
    Wasm.exec (fuel+1) c.m st (b.source (c.update ps ls)) rest env
  native : Interval c.n a.words b.words bytes steps

variable {c : Context} {a b d : Point} {p q : Wasm.Program} {ps ls ps' ls' : List Wasm.Value}
  {one two : List UInt8} {peak peak' steps count : Nat}

theorem Segment.flow (h : Segment c a b p one peak steps) :
    Flow c a b c.params c.locals p one peak steps :=
  ⟨h.simple, h.compile, h.wasm, h.native⟩

theorem Flow.append (h : Flow c a b ps ls p one peak steps)
    (g : Flow (c.update ps ls) b d ps' ls' q two peak' count) :
    Flow c a d ps' ls' (p ++ q) (one ++ two) (max peak peak') (steps + count) := by
  refine ⟨?_, ?_, ?_, h.native.append g.native⟩
  · intro i mem
    exact (List.mem_append.mp mem).elim (h.simple i) (g.simple i)
  · intro builder rest
    rw [List.append_assoc, h.compile]
    have next := g.compile (extend builder one peak) rest
    simpa only [Context.update, extend, Nat.max_assoc, List.foldl_append] using next
  · intro α fuel st env rest
    rw [List.append_assoc, h.wasm]
    exact g.wasm fuel st env rest

theorem Flow.lower (h : Flow c a b ps ls p one peak steps) (base : c.base = a.types.length)
    (depth : Nat) (targets : List Target) (builder : Builder) :
    (Native.sequence c.m c.f (depth+1) targets a.types p).run builder =
      .ok (some b.types, extend builder one peak) := by
  rw [sequence_plain _ _ _ _ _ _ h.simple, ← base]
  have run := h.compile builder []
  rw [List.append_nil] at run
  rw [run, plainList]
  rfl

theorem Flow.exec (h : Flow c a b ps ls p one peak steps)
    {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α) :
    Wasm.exec (fuel+1) c.m st (a.source c) p env = .Fallthrough st (b.source (c.update ps ls)) := by
  have run := h.wasm fuel st env []
  rw [List.append_nil] at run
  rw [run, Wasm.exec]

private theorem emit_write (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (b : Builder)
    (tee : Bool) {i src : Nat} (valid : f.locals[i]? = some .i64)
    (above : base ≤ s.length) (atSrc : f.locals.length + s.length = src)
    (fits : 8 * (src+1) < 2^31) :
    (plain m f base (.i64 :: s) (if tee then .localTee i else .localSet i)).run b =
      .ok (if tee then .i64 :: s else s, extend b (pushLocal src i) (src+1)) := by
  obtain ⟨idx, _⟩ := List.getElem?_eq_some_iff.mp valid
  have below : i+1 ≤ src+1 := by omega
  have different : (i == src) = false := by simp; omega
  have lim : 8*(i+1) < 2147483648 := by omega
  have sameType : (Wasm.ValueType.i64 == Wasm.ValueType.i64) = true := rfl
  change 8 * (src+1) < 2147483648 at fits
  cases tee <;>
    simp [plain, valid, atSrc, consume, above, sameType, moveSlot, different, loadA,
      saveA, raw, TextBuffer.append_bytes, slot, StateT.run, StateT.bind, StateT.pure, bind, pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, fits, lim, pushLocal,
      extend, List.foldl_append, Nat.max_assoc, Nat.max_eq_left below]

/-- Source stack just before moving its top word to a local. -/
def Point.top (a : Point) (src : Nat) : Point :=
  ⟨.i64 :: a.types, .i64 (a.words src) :: a.values, a.words⟩

def Point.written (a : Point) (src i : Nat) (tee : Bool) : Point :=
  let output := if tee then a.top src else a
  {output with words := put a.words i (a.words src)}

theorem Flow.write (tee : Bool) {i src : Nat} (valid : c.f.locals[i]? = some .i64)
    (above : c.base ≤ a.types.length) (atSrc : c.f.locals.length + a.types.length = src)
    (room : src < c.n) (fits : 8 * (src+1) < 2^31)
    (update : ((a.top src).source c).set? i (.i64 (a.words src)) =
      some ⟨ps, ls, .i64 (a.words src) :: a.values⟩)
    (enc : checkFill ((pushLocal src i).map UInt8.toBitVec) 0 i (.localWord src) = true) :
    Flow c (a.top src) (a.written src i tee) ps ls
      [if tee then .localTee i else .localSet i] (pushLocal src i) (src+1) 2 := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp valid
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases tee <;> simp [straight]
  · intro builder rest
    have emit := plain_cons rest (emit_write c.m c.f c.base a.types builder tee valid above atSrc fits)
    cases tee <;> exact emit
  · intro α fuel st env rest
    have value : ((a.top src).source c).values = .i64 (a.words src) :: a.values := rfl
    cases tee <;> simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, Wasm.exec,
      Wasm.execOne.eq_def, value, update] <;> rfl
  · exact Interval.fill (arg := .localWord src) room (show i < c.n by omega) enc
      (by simp [pushLocal, Native.word, Native.le, Input.width])

#print axioms Segment.flow
#print axioms Flow.append
#print axioms Flow.exec
#print axioms Flow.lower
#print axioms Flow.write

end LeanExe.X86.Slot
