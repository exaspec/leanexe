module

public import DirectX86.SourceTypes

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

def Stack (ts : List ValueType) (base vs : List Value) :=
  ∃ xs, vs = xs ++ base ∧ typed xs ts.reverse

variable {vs base : List Value} {ts us : List ValueType} {x : Value} {t : ValueType}

theorem Stack.empty : Stack [] base base := ⟨[],rfl,trivial⟩

theorem Stack.nil (a : Stack [] base vs) : vs = base := by
  obtain ⟨xs,rfl,ok⟩ := a
  cases xs <;> first | rfl | contradiction

theorem Stack.one (a : Stack [t] base vs) :
    ∃ v, vs = v::base ∧ hasType v t := by
  obtain ⟨xs,rfl,ok⟩ := a
  cases xs with
  | nil => contradiction
  | cons v tl =>
    obtain ⟨hd,last⟩ := show hasType v t ∧ typed tl [] from ok
    cases tl <;> first | contradiction | exact ⟨v,rfl,hd⟩

theorem Stack.push (ok : hasType x t) : Stack [t] base (x::base) :=
  ⟨[x],rfl,show hasType x t ∧ True from ⟨ok,trivial⟩⟩

theorem Stack.split (a : Stack (ts ++ us) base vs) :
    ∃ mid, Stack ts base mid ∧ Stack us mid vs := by
  obtain ⟨xs,rfl,ok⟩ := a
  rw [List.reverse_append] at ok
  obtain ⟨ys,zs,rfl,ty,tz⟩ := ok.split
  exact ⟨_,⟨zs,rfl,tz⟩,⟨ys,List.append_assoc ..,ty⟩⟩

theorem Stack.join {mid} (a : Stack ts base mid) (b : Stack us mid vs) :
    Stack (ts ++ us) base vs := by
  obtain ⟨ys,rfl,ty⟩ := b
  obtain ⟨zs,rfl,tz⟩ := a
  exact ⟨ys ++ zs,(List.append_assoc ..).symm,by rw [List.reverse_append]; exact ty.append tz⟩

theorem Stack.pair {u : ValueType} (a : Stack [t,u] base vs) :
    ∃ v w, vs = v::w::base ∧ hasType v u ∧ hasType w t := by
  obtain ⟨xs,first,rest⟩ := Stack.split (ts := [t]) (us := [u]) a
  obtain ⟨w,rfl,tw⟩ := first.one
  obtain ⟨v,rfl,tv⟩ := rest.one
  exact ⟨v,w,rfl,tv,tw⟩

theorem Stack.take (a : Stack ts base vs) : typed (vs.take ts.length) ts.reverse := by
  obtain ⟨xs,rfl,ty⟩ := a
  have len : xs.length = ts.length := by simpa using ty.length
  rwa [← len,List.take_left]

theorem Stack.drop (a : Stack ts base vs) : vs.drop ts.length = base := by
  obtain ⟨xs,rfl,ty⟩ := a
  have len : xs.length = ts.length := by simpa using ty.length
  rw [← len,List.drop_left]

theorem Stack.args (a : Stack ts base vs) : typed (vs.take ts.length).reverse ts := by
  simpa using a.take.rev

theorem Stack.prefix {n} (a : Stack ts base vs) (len : n = ts.length) :
    vs.take n ++ base = vs := by rw [len,← a.drop,List.take_append_drop]

theorem type_i32 (h : hasType x .i32) : ∃ n, x = .i32 n := by
  cases x <;> first | contradiction | exact ⟨_,rfl⟩

theorem type_i64 (h : hasType x .i64) : ∃ n, x = .i64 n := by
  cases x <;> first | contradiction | exact ⟨_,rfl⟩

theorem type_f32 (h : hasType x .f32) : ∃ n, x = .f32 n := by
  cases x <;> first | contradiction | exact ⟨_,rfl⟩

theorem type_f64 (h : hasType x .f64) : ∃ n, x = .f64 n := by
  cases x <;> first | contradiction | exact ⟨_,rfl⟩

#print axioms Stack.split
#print axioms Stack.args

end LeanExe.X86.Execution.Fuel
