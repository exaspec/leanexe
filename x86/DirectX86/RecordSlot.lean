module

public import DirectX86.FillSlot

/-! The index expression used by the release helper for a record's child.
Locals 3 and 9 are the payload address and the index into the record. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def inputs : List Byte :=
  [0x48,0x8b,0x84,0x24,24,0,0,0, 0x48,0x89,0x84,0x24,104,0,0,0,
   0x48,0x8b,0x84,0x24,72,0,0,0, 0x48,0x89,0x84,0x24,112,0,0,0,
   0x48,0xb8,8,0,0,0,0,0,0,0, 0x48,0x89,0x84,0x24,120,0,0,0]

theorem matches_append {bytes : List Byte} {off len : Nat} {i : Instr}
    (h : matchesOp bytes off len i = true) (more : List Byte) :
    matchesOp (bytes ++ more) off len i = true := by
  simp only [matchesOp, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h ⊢
  refine ⟨by omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact h.2

theorem fill_append {bytes : List Byte} {off dst : Nat} {arg : Input}
    (h : checkFill bytes off dst arg = true) (more : List Byte) :
    checkFill (bytes ++ more) off dst arg = true := by
  simp only [checkFill, Bool.and_eq_true] at h ⊢
  exact ⟨matches_append h.1 more, matches_append h.2 more⟩

theorem loads :
    checkFill inputs 0 13 (.localWord 3) = true ∧
    checkFill inputs 16 14 (.localWord 9) = true ∧
    checkFill inputs 32 15 (.literal 8) = true := by decide +kernel

def ready (ws : Words) : Words := put (put (put ws 13 (ws 3)) 14 (ws 9)) 15 8

theorem prepare {X : Setting} {start : Nat} {sp : U64} {more : List Byte}
    {a : IntRegs} {v : MachineView} {ws : Words}
    (initial : At X start (inputs ++ more) sp 16 ws 0 a v) :
    Reaches X (At X start (inputs ++ more) sp 16 (ready ws) 50) 6 a v := by
  obtain ⟨obj, idx, width⟩ := loads
  refine (fill initial (arg := .localWord 3) (by decide : 3 < 16) (by decide : 13 < 16)
    (fill_append obj more)).bind (k := 4) fun _ _ first => ?_
  refine (fill first (arg := .localWord 9) (by decide : 9 < 16) (by decide : 14 < 16)
    (fill_append idx more)).bind (k := 2) fun _ _ second => ?_
  exact fill second (arg := .literal 8) trivial (by decide : 15 < 16) (fill_append width more)

#print axioms prepare


def ChildStep (one two : List Byte) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (ws : Words) (a : IntRegs) (v : MachineView),
    At X start (inputs ++ (one ++ two)) sp 16 ws 0 a v →
    Reaches X (fun b w =>
      b.rip = pc start (50 + one.length + two.length) ∧
      b.gpr.get .rsp = sp ∧
      PointsTo w.kernel.space X.footprint w.mem .read (addr sp 13).toNat
        (Bits.toBytes (ws 3 + ws 9 * 8).toBitVec)) 14 a v

theorem child_step {one two : List Byte}
    (run : ∀ x y : UInt64, Pair 13 one two x y 8 (y*8) (x+y*8)) :
    ChildStep one two := by
  intro X start sp ws a v initial
  refine (prepare initial).bind (k := 8) fun b w after => ?_
  obtain ⟨rip, rsp, h⟩ := after
  have arithmetic := run (ws 3) (ws 9) X w b (start+50)
  dsimp only at arithmetic
  rw [rsp] at arithmetic
  have complete := h.text.drop inputs.length
  rw [List.drop_left] at complete
  have suffix := complete.drop one.length
  rw [List.drop_left] at suffix
  have below := h.before
  have low := h.low
  have len : inputs.length = 50 := rfl
  rw [List.length_append, List.length_append, len] at below low
  have p := h.address (by decide : 13 < 16)
  have q := h.address (by decide : 14 < 16)
  have r := h.address (by decide : 15 < 16)
  unfold addr at p q r
  have pq : (sp + disp 14).toNat = (sp + disp 13).toNat + 8 := by omega
  have qr : (sp + disp 15).toNat = (sp + disp 14).toNat + 8 := by omega
  have done := arithmetic h.apart rip (by omega) (by omega) complete.left suffix
    (h.limits (by decide : 13 < 16)).1 pq qr (h.limits (by decide : 15 < 16)).2
    (h.data 13 (by decide) _ (.inl rfl)) (h.data 13 (by decide) _ (.inr rfl))
    (h.data 14 (by decide) _ (.inl rfl)) (h.data 14 (by decide) _ (.inr rfl))
    (h.data 15 (by decide) _ (.inl rfl))
  refine done.mono fun c u result => ?_
  obtain ⟨mid, _, first, last, saved⟩ := result
  refine ⟨?_, ?_, saved⟩
  · rw [last.1]
    simp only [pc, Nat.add_assoc]
  · rw [last.2.1, first.2.1]
    simp [Table.get_set, rsp]

theorem child_source {α} (fuel : Nat) (m : Wasm.Module)
    (st : Wasm.Store α) (env : Wasm.HostEnv α) (l : Wasm.Locals) (x y : UInt64)
    (obj : l.get 3 = some (.i64 x)) (slot : l.get 9 = some (.i64 y)) :
    Wasm.exec (fuel+1) m st l [.localGet 3, .localGet 9, .constI64 8, .mulI64, .addI64] env =
      .Fallthrough st {l with values := .i64 (x+y*8) :: l.values} := by
  have slot' : ({l with values := .i64 x :: l.values} : Wasm.Locals).get 9 =
      some (.i64 y) := slot
  simp only [Wasm.exec, Wasm.execOne.eq_def, obj, slot']

#print axioms child_step
#print axioms child_source

end LeanExe.X86.Slot
