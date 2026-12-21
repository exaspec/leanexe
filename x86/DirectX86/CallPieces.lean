module

public import DirectX86.InvokeRange
public import DirectX86.ReadNarrow

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {ts ps rs : Stack} {ty : ValueType} {f : Frame} {m : Module} {base : Nat}

def cleanOne (j : Nat) (ty : ValueType) : Build Unit := do
  if ty == .i32 || ty == .f32 then
    loadA j
    narrow ty
    saveA j

def cleanResults : Nat → Stack → Build Unit
  | _, [] => pure ()
  | j, ty::ts => do
    cleanOne j ty
    cleanResults (j+1) ts

private def oneResult (first : Nat) (ty : ValueType) (s : Std.Legacy.Range) :
    Build (ForInStep Std.Legacy.Range) :=
  match Std.Stream.next? s with
  | none => pure (.done s)
  | some (j,rest) => do
    if ty == .i32 || ty == .f32 then
      loadA (first+j)
      narrow ty
      saveA (first+j)
    pure (.yield rest)

private theorem clean_eq (first i stop : Nat) (ts : Stack) (lim : i + ts.length ≤ stop) :
    (forIn ts [i:stop] (oneResult first) >>= fun _ => pure ()) =
    cleanResults (first+i) ts := by
  induction ts generalizing i with
  | nil => simp only [List.forIn_nil,pure_bind,cleanResults]
  | cons t ts ih =>
    have lt : i < stop := by simp only [List.length_cons] at lim; omega
    have step : oneResult first t [i:stop] = (do
        cleanOne (first+i) t
        pure (.yield [i+1:stop])) := by
      simp only [oneResult,Std.Stream.next?,lt,↓reduceIte,cleanOne]
      split <;> simp only [bind_assoc,pure_bind]
    rw [List.forIn_cons,step,cleanResults]
    simp only [bind_assoc,pure_bind,ih (i+1) (by simp only [List.length_cons] at lim; omega)]
    rw [Nat.add_assoc]

def cleanup (m : Module) (i first : Nat) (rs : Stack) : Build Unit := do
  if i < m.imports.length then cleanResults first rs

def callPieces (m : Module) (f : Frame) (base i : Nat) (s ps rs : Stack) : Build Stack := do
  let tail ← consume base s ps.reverse
  let first := f.locals.length + tail.length
  invoke f i first (max ps.length rs.length)
  cleanup m i first rs
  return rs.reverse ++ tail

theorem call_eq (ok : Native.signature m i = .ok (ps,rs)) :
    call m f base ts i = callPieces m f base i ts ps rs := by
  have lift : (liftM (Native.signature m i) : Build (Stack × Stack)) = pure (ps,rs) := by
    rw [ok]; rfl
  unfold call callPieces
  rw [lift,pure_bind]
  by_cases imp : i < m.imports.length
  · have clean (pos : Nat) : cleanResults pos rs =
        (forIn rs [0:rs.length] (oneResult pos) >>= fun _ => pure ()) :=
      (clean_eq pos 0 rs.length rs (by omega)).symm
    simp only [cleanup,imp,↓reduceIte,clean,bind_assoc,pure_bind]
    rfl
  · simp only [cleanup,imp,↓reduceIte,pure_bind]

theorem Stays.cleanOne_t (j : Nat) (ty : ValueType) : Stays body (cleanOne j ty) := by
  unfold cleanOne
  with_reducible (repeat' first | apply narrow_t | range_step | intro)

theorem Stays.cleanResults_t (j : Nat) (ts : Stack) : Stays body (cleanResults j ts) := by
  induction ts generalizing j with
  | nil => exact ret _
  | cons t ts ih => exact Stays.bind (cleanOne_t j t) (fun _ => ih _)

theorem Stays.cleanup_t (m : Module) (i first : Nat) (rs : Stack) :
    Stays body (cleanup m i first rs) := by
  unfold cleanup
  split
  · exact cleanResults_t _ _
  · exact ret _

#print axioms call_eq

end LeanExe.X86.Native.Interval
