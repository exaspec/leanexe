module

public import DirectX86.SetTrap
public import DirectX86.Touch

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Native

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {i idx off : Nat} {fn : Wasm.Function}
    {x y : Machine} {h : Host α} {old new delta : UInt64} {rest : List Wasm.Value}

theorem body_fits (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off) (code : Nat) :
    code + (off+38) + (bodyCode im off (stopOffset im (m.imports.length+i))).length ≤
      code + im.code.size := by
  obtain ⟨lo, hi, _⟩ := frame_at built found entry
  rw [bodyCode, chunk_length _ _ _ (by omega)]
  omega

theorem Start.atEntry {args}
    (start : Start m im X s h idx st args x) (entry : im.entries[idx]? = some off)
    (rip : x.a.rip = pc s.code off) :
    Ready m im idx X s args st x.a x.v := ⟨start.1, off, entry, rip⟩

theorem Placed.emptyVector {w : MachineView} (p : Placed s m im) :
    VectorAt X w s.vector [] := by
  have bound : s.vector.toNat + 8*s.count < 2^47 := p.low s.args (by simp [Site.regions])
  simp [VectorAt]
  omega

theorem Placed.outVector {v w : MachineView} (p : Placed s m im)
    (room : 0 < s.count) (held : word X v s.vector.toNat new.toBitVec)
    (refund : Writes X s.debit.contains v w) : VectorAt X w s.vector [.i64 new] := by
  have bound : s.vector.toNat + 8*s.count < 2^47 := p.low s.args (by simp [Site.regions])
  have here : word X w s.vector.toNat new.toBitVec := by
    apply refund.word held
    intro j hit debit
    apply (p.args (r := s.context) (by simp)).exclude _ (Site.in_context debit)
    simp only [Region.contains, Site.args] at hit ⊢
    omega
  refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
  intro j val get
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst val
    exact ⟨new.toBitVec, rfl, here _ (.inl rfl)⟩
  | succ => simp at get

theorem setTrap_call (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off)
    (head : st.globals.globals = .i64 old :: rest)
    (stable : h.stable X) (start : Start m im X s h (m.imports.length+i) st [] x)
    (rip : x.a.rip = pc s.code off)
    (enough : charge m im (m.imports.length+i) ≤ s.budget.toNat)
    (space : charge m im (m.imports.length+i) ≤ s.stackBytes)
    (room : 0 < readWord im.code (off+34) / 8)
    (ok : setTrapOK (bodyCode im off (stopOffset im (m.imports.length+i))) new = true) :
    Runs X (callback m im X s h) (fun y => Returned m im X s h x
      {st with globals := ⟨.i64 new :: rest⟩} 1 [] y ∧
      word X y.v (s.stackTop-8) s.returnTo) [] x := by
  have call := start.atEntry entry rip
  have first : st.globals.globals[0]? = some (.i64 old) := by rw [head]; rfl
  have pos : 0 < m.globals.length := call.data.toShape.length ▸ (List.getElem?_eq_some_iff.mp first).1
  have allowed := call.placed.outputs pos
  have run := Body.invoke built found entry call enough space allowed (fun f =>
    setTrap call.placed call.data first f room (body_fits built found entry s.code) ok)
  refine Runs.bind (xs := []) (ys := []) (of_reaches run x.f) ?_
  rintro y ⟨back, fp⟩
  have data := back.replaceFirst call.placed call.data head (new := new) (fun _ p => p)
  exact .done ⟨Back.after (y := y) call start stable allowed rfl back fp rfl data
    call.placed.emptyVector, back.saved⟩

theorem touch_call (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off)
    (head : st.globals.globals = .i64 old :: rest)
    (stable : h.stable X) (start : Start m im X s h (m.imports.length+i) st [.i64 delta] x)
    (rip : x.a.rip = pc s.code off)
    (enough : charge m im (m.imports.length+i) ≤ s.budget.toNat)
    (space : charge m im (m.imports.length+i) ≤ s.stackBytes)
    (room : 2 < readWord im.code (off+34) / 8)
    (ok : touchOK (bodyCode im off (stopOffset im (m.imports.length+i))) = true) :
    Runs X (callback m im X s h) (Returned m im X s h x
      {st with globals := ⟨.i64 (delta+old) :: rest⟩} 0 [.i64 (delta+old)]) [] x := by
  have call := start.atEntry entry rip
  have first : st.globals.globals[0]? = some (.i64 old) := by rw [head]; rfl
  have pos : 0 < m.globals.length := call.data.toShape.length ▸ (List.getElem?_eq_some_iff.mp first).1
  have available : 0 < s.count := by
    obtain ⟨t, _, typed, fits⟩ := call.fits
    have len := typed.length
    rw [List.length_cons, List.length_nil] at len
    omega
  have allowed := call.placed.outputs pos
  have run := Body.invoke built found entry call enough space allowed (fun f =>
    touch call.toPrepared first f available room (body_fits built found entry s.code) ok)
  refine Runs.bind (xs := []) (ys := []) (of_reaches run x.f) ?_
  rintro y ⟨back, fp⟩
  have data := back.replaceFirst call.placed call.data head (new := delta+old) (fun _ p => p.1)
  obtain ⟨u, post, refund⟩ := back.post
  exact .done (Back.after (y := y) call start stable allowed rfl back fp rfl data
    (call.placed.outVector available post.2 refund))

#print axioms setTrap_call
#print axioms touch_call

end LeanExe.X86.Execution
