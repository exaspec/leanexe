module

public import DirectX86.TypedLoopCheck

/-! Lift successful typed executions, including native back edges, to
the reservation and postcondition for a linked scalar entry. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem LoopBody.finishRun (h : LoopBody m im i fn) (lookup : m.funcs[i]? = some fn)
    (children : Children m im e pos (fn.body ++ sites fn)) {args : Words} (scratch : Words)
    {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {y : Value}
    (source : run fuel m (m.imports.length+i) st (params fn.params args).reverse host = .Success [y] st) :
    Finish m im e pos h.off fn.numParams h.n h.body (fn.body ++ sites fn)
      (Copy.placed scratch args fn.numParams) (bits y) .unlimited
      (fn.numParams+fn.locals.length) := by
  let ws := Copy.placed scratch args fn.numParams
  let first := zeroLocals ws fn.numParams fn.locals.length
  have len : (params fn.params args).reverse.length = fn.numParams := by simp [Function.numParams]
  rw [run_def (f := fn) (List.getElem?_eq_none (by omega)) (by simpa using lookup),
    ← Flat.finish_out, ← h.steps.packed] at source
  have input : Flat.pack (Control.inputs fn (params fn.params args).reverse) =
      state (fn.params ++ fn.locals) first [] := by
    rw [Control.inputs, ← len, List.take_length, List.reverse_reverse]
    simp only [Flat.pack, state, first, ws, Function.toLocals, Function.numParams,
      initial _ _ _ h.scalarLocals, params_placed]
  rw [input] at source
  have ends : exec fuel m st (state (fn.params ++ fn.locals) first []) fn.body host ≠ .OutOfFuel := by
    intro bad
    rw [bad, finish] at source
    contradiction
  obtain ⟨us, vs, ok, _, eval, path⟩ := h.steps.run (e := e) (pos := pos)
    (fun j f mem => children j f (covered_calls h.cover mem)) .nil ends
  rw [h.out] at ok
  rw [h.stop, List.length_append] at path
  cases ok with
  | @cons _ _ v _ top tail =>
    cases tail
    rw [eval, finish] at source
    have eq : v = y := by
      simpa only [state, h.results, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, ← len, List.drop_length, List.cons_append, List.nil_append,
        Result.Success.injEq, List.cons.injEq, and_true] using source
    subst y
    have word : bits v = us (fn.numParams + fn.locals.length) := by
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top.word
    intro X b w base bp low ptr balance start text ct bound reserve active
    refine (active.zero ct h.space h.zero).bind ?_
    intro c t point
    obtain ⟨r, covers, backed⟩ := reserve
    refine (path ct bound ⟨r, fun j mem => covers j (covered_calls h.cover mem), backed⟩ point).bind ?_
    exact fun _ _ done => .done ⟨us, word.symm, done⟩

def OnSuccess (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off, im.entries[idx]? = some off ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {args : Words} {v : Value},
      run fuel m idx st (params fn.params args).reverse host = .Success [v] st →
      Delivers m im e pos i fn off args (bits v)

theorem loops_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : loops m im i fn = true) :
    OnSuccess m im e pos i fn := by
  obtain ⟨found, valid⟩ := Bool.and_eq_true_iff.mp ok
  let h := (loopBody m im i fn).get found
  have children := children_of (rounds_ok image same _) valid
  obtain ⟨reject, stop, size, space, checks, contract, mapped⟩ :=
    linkedFrame image same lookup h.here h.frame
  refine ⟨h.off, h.here, reject, ?_⟩
  intro α st host fuel args v source
  unfold Delivers
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro X a w base count sp bp low p q balance caller scratch setup reserve below depth vec policy paid room nonempty
  exact Finish.invoke (h.finishRun lookup children (args := args) scratch source)
    contract mapped checks space (Nat.le_add_right _ _)
    setup reserve (by omega) depth vec policy paid room nonempty

#print axioms LoopBody.finishRun
#print axioms loops_ok

end LeanExe.X86.Native.Typed
