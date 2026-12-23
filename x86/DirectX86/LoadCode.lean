module

public import DirectX86.Segment

/-! Exact bytes and relocation emitted for an i64 load from linear memory. -/

@[expose] public section

namespace LeanExe.X86.Bounds
open LeanExe.X86.Native LeanExe.X86.Slot

def loadBytes (i : Nat) (off : UInt32) (delta : Nat) : List UInt8 :=
  [0x48,0x8b,0x84,0x24] ++ word (8*i) ++
  [0x89,0xc0,0xb9] ++ word off.toNat ++ [0x48,0x01,0xc8,0x48,0x8d,0x48,8] ++
  [0x49,0x8b,0x54,0x24,8,0x48,0xc1,0xe2,16,0x48,0x39,0xd1] ++ [0x0f,0x87] ++
  word delta ++ [0x49,0x03,0x04,0x24] ++ [0x48,0x8b,0] ++ [0x48,0x89,0x84,0x24] ++ word (8*i)

theorem load_size (i : Nat) (off : UInt32) (d : Nat) :
    (loadBytes i off d).length = 55 := by simp [loadBytes, word, le]

def reserveLoad (b : Builder) (f : Frame) (i : Nat) (off : UInt32) : Builder :=
  {extend b (loadBytes i off 0) (i+1) with links := b.links.push (b.code.size + 36, f.bounds)}

private theorem pushSize (c : ByteArray) (xs : List UInt8) :
    (xs.foldl ByteArray.push c).size = c.size + xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega

private theorem wordLength (x : Nat) : (word x).length = 4 := by simp [word, le]

theorem access_load (f : Frame) (b : Builder) (off : UInt32) {i : Nat}
    (fits : 8 * (i+1) < 2^31) :
    (access f i off 8 false).run b = .ok ((), reserveLoad b f i off) := by
  unfold access loadA saveA slot
  simp only [fits, ite_true]
  simp only [raw, TextBuffer.append_bytes, jcc, rel, here, TextBuffer.size_bytes, StateT.run, StateT.bind, StateT.pure, bind, pure, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, Except.pure, reserveLoad, extend, loadBytes, List.foldl_append, Nat.max_assoc,
    Nat.max_self, pushSize, List.length_cons, List.length_nil, wordLength, Bool.false_eq_true,
    ite_false]
  rfl

theorem emit_load64 (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (b : Builder)
    (off : UInt32) (memory : m.memory.isNone = false) {i : Nat}
    (above : base ≤ s.length) (atSrc : f.locals.length + s.length = i)
    (fits : 8 * (i+1) < 2^31) :
    (plain m f base (.i32 :: s) (.load64 off)).run b =
      .ok (.i64 :: s, reserveLoad b f i off) := by
  have lower : plain m f base (.i32 :: s) (.load64 off) =
      memoryOp m f base (.i32 :: s) off 8 false := rfl
  have sameType : (Wasm.ValueType.i32 == Wasm.ValueType.i32) = true := rfl
  have accessRun := access_load f b off fits
  change access f i off 8 false b = _ at accessRun
  rw [lower]
  simp [memoryOp, memory, consume, above, sameType, atSrc, StateT.run, StateT.bind,
    StateT.pure, bind, pure, Except.bind, Except.pure, accessRun]

#print axioms emit_load64

end LeanExe.X86.Bounds
