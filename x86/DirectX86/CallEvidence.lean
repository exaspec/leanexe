module

public import DirectX86.CleanResults
public import DirectX86.Departures

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Execution Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {ts ps rs : Stack} {ty : FuncType} {f : Frame} {m : Module} {base ret stop : Nat}

def needed (ty : FuncType) := max ty.params.length ty.results.length

theorem signature_of_native (ok : Native.signature m i = .ok (ps,rs)) :
    Execution.signature m i = some ⟨ps,rs⟩ ∧ i < m.imports.length + m.funcs.length := by
  by_cases imp : i < m.imports.length
  · have found := List.getElem?_eq_getElem imp
    simp only [Native.signature, found, Except.pure, Pure.pure] at ok
    cases ok
    exact ⟨by rw [Execution.signature, ite_eq_left imp, found]; rfl, by omega⟩
  have empty : m.imports[i]? = none := List.getElem?_eq_none (by omega)
  unfold Native.signature at ok
  rw [empty] at ok
  cases found : m.funcs[i-m.imports.length]? with
  | none => rw [found] at ok; contradiction
  | some fn =>
    have := (List.getElem?_eq_some_iff.mp found).1
    rw [found] at ok
    cases ok
    exact ⟨by rw [Execution.signature, ite_eq_right imp, found]; rfl, by omega⟩

theorem call_info (gen : Generated m v.image v.labels)
    (ok : Native.signature m i = .ok (ps,rs)) :
    ∃ ty target, Execution.signature m i = some ty ∧ ps = ty.params ∧ rs = ty.results ∧
      LabelAt v i target ∧ v.image.entries[i]? = some target := by
  obtain ⟨sig, bound⟩ := signature_of_native ok
  obtain ⟨len, entry⟩ := entryOffsets_ok gen.table
  obtain ⟨target, mark, pos⟩ := entry i (by omega)
  exact ⟨_, target, sig, rfl, rfl, mark, pos⟩

structure CallSite (m : Module) (v : View) (n stop i first p q : Nat)
    (ty : FuncType) : Prop where
  signature : Execution.signature m i = some ty
  window : Window n first (needed ty)
  destination : ∃ target, v.image.entries[i]? = some target ∧
    CallBytes v.image p first target (stop-21)
  results : ∃ a b : Builder, a.code.size = p+24 ∧ b.code.size = q ∧
    Seen v (cleanup m i first ty.results) a () b

theorem Seen.call (h : Seen v (Native.call m v.frame base ts i) a rs b)
    (gen : Generated m v.image v.labels) (out : Departures v ret stop) (room : v.slots ≤ n/8) :
    ∃ (ty : FuncType) (tail : Stack), ts = ty.params.reverse ++ tail ∧ base ≤ tail.length ∧
      rs = ty.results.reverse ++ tail ∧
      CallSite m v n stop i (v.frame.locals.length+tail.length) a.code.size b.code.size ty := by
  cases hs : Native.signature m i with
  | error e =>
    have bad := h.run
    unfold Native.call at bad
    rw [hs] at bad
    contradiction
  | ok pair =>
    obtain ⟨ps,rs₀⟩ := pair
    obtain ⟨ty,target,sig,rfl,rfl,label,entry⟩ := call_info gen hs
    rw [call_eq hs,callPieces] at h
    obtain ⟨tail,_,consume,rest⟩ := h.split (consume_t _ _ _) (by
      intro t
      exact Stays.bind (invoke_t _ _ _ _) fun _ => Stays.bind (cleanup_t _ _ _ _) fun _ => Stays.ret _)
    obtain ⟨_,_,jump,rest⟩ := rest.split (invoke_t _ _ _ _) (fun _ =>
      Stays.bind (cleanup_t _ _ _ _) fun _ => Stays.ret _)
    obtain ⟨_,_,clean,finish⟩ := rest.split (cleanup_t _ _ _ _) (fun _ => Stays.ret _)
    obtain ⟨rfl,rfl⟩ := finish.pure
    obtain ⟨rfl,level,rfl⟩ := consume.consume
    obtain ⟨fit,bytes,pos⟩ := jump.invoke room label out.exit
    exact ⟨ty,tail,rfl,level,rfl,sig,fit,⟨target,entry,bytes⟩,_,_,pos,rfl,clean⟩

#print axioms Seen.call

end LeanExe.X86.Native.Interval
