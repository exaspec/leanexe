module

public import DirectX86.LoopGuard
public import DirectX86.RecordLocal

/-! The ordered fixups for an unsigned loop test followed by br_if 1.
Both the innermost loop and its enclosing block carry no stack values. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Native LeanExe.X86.Slot

def cmpBytes (i : Nat) : List UInt8 :=
  [0x48,0x8b,0x84,0x24] ++ word (8*i) ++ [0x48,0x8b,0x8c,0x24] ++ word (8*(i+1)) ++
  [0x48,0x39,0xc8,0x0f,0x93,0xc0,0x0f,0xb6,0xc0,0x48,0x89,0x84,0x24] ++ word (8*i)

theorem emit_ge (m : Wasm.Module) (f : Frame) (base : Nat) (tail : Stack)
    (b : Builder) (above : base ≤ tail.length) {i : Nat}
    (atPos : f.locals.length + tail.length = i) (fits : 8 * (i+2) < 2^31) :
    (plain m f base (.i64 :: .i64 :: tail) .geUI64).run b =
      .ok (.i32 :: tail, Slot.extend b (cmpBytes i) (i+2)) := by
  have eq : plain m f base (.i64 :: .i64 :: tail) .geUI64 =
      numeric f base (.i64 :: .i64 :: tail) (compareWords .i64 3) := rfl
  rw [eq]
  have fits' : 8 * (i+1) < 2^31 := by omega
  have sameType : (Wasm.ValueType.i64 == Wasm.ValueType.i64) = true := rfl
  change 8 * (i+2) < 2147483648 at fits
  change 8 * (i+1) < 2147483648 at fits'
  simp [numeric, compareWords, setcc, bin, consume, above, atPos, loadA, loadC, saveA, raw, TextBuffer.append_bytes,
    slot, StateT.run, StateT.bind, StateT.pure, bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, sameType,
    fits, fits', cmpBytes, Slot.extend, List.foldl_append]

def jumpBytes (i skip exit : Nat) : List UInt8 :=
  [0x48,0x8b,0x84,0x24] ++ word (8*i) ++ [0x85,0xc0,0x0f,0x84] ++ word skip ++ [0xe9] ++ word exit

def guarded (b : Builder) (i exit : Nat) : Builder :=
  {Slot.extend b (jumpBytes i 0 0) (i+1) with
    labels := (b.labels.push none).set! b.labels.size (some (b.code.size+21))
    links := (b.links.push (b.code.size+12,b.labels.size)).push (b.code.size+17,exit)}

def testCode (f : Frame) (exit : Label) : Build (Option Stack) := do
  let done ← fresh
  let stack ← exitIfZero f 0 [.i32] done
  branch f 0 stack ⟨exit,0,[]⟩
  mark done
  return some stack

private theorem pushes (c : ByteArray) (xs : List UInt8) :
    (xs.foldl ByteArray.push c).size = c.size + xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega

private theorem wordLength (x : Nat) : (word x).length = 4 := by simp [word, le]

theorem test_code (f : Frame) (b : Builder) (exit : Label) {i : Nat} (eq : f.locals.length = i)
    (fits : 8*(i+1) < 2^31) :
    (testCode f exit).run b = .ok (some [], guarded b i exit) := by
  change 8*(i+1) < 2147483648 at fits
  have sameType : (Wasm.ValueType.i32 == Wasm.ValueType.i32) = true := rfl
  simp [testCode, fresh, exitIfZero, branch, consume, sameType, loadA, slot, eq, fits,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, jump, jcc, rel, raw, TextBuffer.append_bytes, here, TextBuffer.size_bytes,
    mark, StateT.run, StateT.bind, StateT.pure, bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, Except.pure, guarded, Slot.extend, jumpBytes, List.foldl_append, pushes, wordLength]
  rfl

def header : Wasm.Program := [.localGet 9, .localGet 6, .geUI64, .br_if 1]

theorem guard_sequence (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (top exit : Label) :
    Native.sequence m f (depth+1) (⟨top,0,[]⟩ :: ⟨exit,0,[]⟩ :: targets) [] header =
    (do
      let t ← plain m f 0 [] (.localGet 9)
      let u ← plain m f 0 t (.localGet 6)
      let v ← plain m f 0 u .geUI64
      let done ← fresh
      let stack ← exitIfZero f 0 v done
      branch f 0 stack ⟨exit,0,[]⟩
      mark done
      return some stack) := by
  rw [Native.sequence.eq_2]
  simp only [header, List.forIn_cons, List.forIn_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, bind_assoc, pure_bind, List.length_nil]

#print axioms emit_ge
#print axioms test_code

end LeanExe.X86.Loop
