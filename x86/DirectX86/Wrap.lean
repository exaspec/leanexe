module

public import DirectX86.LocalFlow

/-! The i64-to-i32 conversion in a linear-memory address. A 32-bit
register write clears the upper half of the 64-bit operand slot. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Native LeanExe.X86.Dispatch

def low32 (x : UInt64) := UInt32.ofNat (x.toNat % 2^32)

def truncateA : Instr := .move (.mov .b32 (.reg (.low .rax) (.reg (.low .rax))))

def wrapBytes (i : Nat) : List UInt8 :=
  [0x48,0x8b,0x84,0x24] ++ Native.word (8*i) ++ [0x89,0xc0] ++ [0x48,0x89,0x84,0x24] ++ Native.word (8*i)

def checkWrap (i : Nat) : Bool :=
  let code := (wrapBytes i).map UInt8.toBitVec
  matchesOp code 0 8 (load .rax (disp i)) &&
    matchesOp code 8 2 truncateA && matchesOp code 10 8 (store (disp i))

theorem truncate {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set .rax (((a.gpr.get .rax).setWidth 32).setWidth 64)) x.mem) :
    s.Computes truncateA a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

private theorem clipped (x : UInt64) :
    (x.toBitVec.setWidth 32).setWidth 64 = (low32 x).toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [low32, BitVec.toNat_setWidth]

private theorem emit_wrap (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (b : Builder)
    {i : Nat} (above : base ≤ s.length) (atSrc : f.locals.length + s.length = i)
    (fits : 8 * (i+1) < 2^31) :
    (plain m f base (.i64 :: s) .wrapI64).run b =
      .ok (.i32 :: s, extend b (wrapBytes i) (i+1)) := by
  have lower : plain m f base (.i64 :: s) .wrapI64 =
      numeric f base (.i64 :: s) (unary .i64 .i32 [0x89,0xc0]) := rfl
  have sameType : (Wasm.ValueType.i64 == Wasm.ValueType.i64) = true := rfl
  change 8 * (i+1) < 2147483648 at fits
  rw [lower]
  simp [numeric, unary, consume, above, sameType, atSrc, loadA, saveA, raw, TextBuffer.append_bytes, slot, StateT.run,
    StateT.bind, StateT.pure, bind, pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Except.bind, Except.pure, fits, extend, wrapBytes, List.foldl_append]

theorem Interval.wrap {n i : Nat} (ws : Words) (lt : i < n) (ok : checkWrap i = true) :
    Interval n ws (put ws i (low32 (ws i)).toUInt64) (wrapBytes i) 3 := by
  intro X start sp a v pre post body init
  obtain ⟨rip, rsp, cells⟩ := init
  simp only [checkWrap, Bool.and_eq_true] at ok
  obtain ⟨⟨read, cast⟩, write⟩ := ok
  obtain ⟨align, low⟩ := cells.limits lt
  have width : (wrapBytes i).length = 18 := by simp [wrapBytes, Native.word, Native.le]
  rw [width]
  refine step cells.text cells.low (matches_inside read pre post) rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) align low
      (cells.data i lt _ (.inl rfl)) ?_
  refine step cells.text cells.low (matches_inside cast pre post) rfl fun _ _ _ _ _ =>
    truncate ?_
  refine step cells.text cells.low (matches_inside write pre post) rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ align low (cells.data i lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, clipped, updated] using
      cells.update lt (low32 (ws i)).toUInt64
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, clipped, updated] using
      cells.outside lt (low32 (ws i)).toUInt64

def wrapped (a : Point) (i : Nat) : Point :=
  ⟨.i32 :: a.types, .i32 (low32 (a.words i)) :: a.values,
    put a.words i (low32 (a.words i)).toUInt64⟩

theorem Segment.wrap {c : Context} {a : Point} {i : Nat} (above : c.base ≤ a.types.length)
    (atSrc : c.f.locals.length + a.types.length = i) (room : i < c.n)
    (fits : 8*(i+1) < 2^31) (ok : checkWrap i = true) :
    Segment c (a.top i) (wrapped a i) [.wrapI64] (wrapBytes i) (i+1) 3 := by
  refine ⟨by simp [straight], ?_, ?_, Interval.wrap _ room ok⟩
  · intro builder rest
    exact plain_cons rest (emit_wrap c.m c.f c.base _ builder above atSrc fits)
  · intro α fuel st env rest
    simp only [List.singleton_append, Point.top, Point.source, Wasm.exec, Wasm.execOne.eq_def]
    rfl

#print axioms Interval.wrap
#print axioms Segment.wrap

end LeanExe.X86.Slot
