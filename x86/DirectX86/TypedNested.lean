module

public import DirectX86.TypedCompose

/-! Lift a typed chain through initialization and the frame, including
the stack reserved for all of its descendant calls. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem Composed.run (h : Composed m im i fn) (lookup : m.funcs[i]? = some fn)
    (children : Children m im e pos (fn.body ++ sites fn)) (args scratch : Words) :
    ∃ v d, Encodes h.result (bits v) v ∧ Source m i fn args v d ∧
      Finish m im e pos h.off fn.numParams h.n h.body (fn.body ++ sites fn)
        (Copy.placed scratch args fn.numParams) (bits v) .unlimited
        (fn.numParams+fn.locals.length) := by
  let ws := Copy.placed scratch args fn.numParams
  let first := zeroLocals ws fn.numParams fn.locals.length
  obtain ⟨us, vs, depth, ok, _, eval, path⟩ := h.steps.run (e := e) (pos := pos) (fun j f mem => children j f (covered_calls h.cover mem)) (ws := first) .nil
  rw [h.out] at ok
  rw [h.stop, List.length_append] at path
  cases ok with
  | @cons _ _ v _ top tail =>
    cases tail
    have word : bits v = us (fn.numParams + fn.locals.length) := by
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top.word
    refine ⟨v, depth, ?_, ?_, ?_⟩
    · rw [word]
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top
    · intro α fuel st host rest
      rw [run_def (f := fn) (List.getElem?_eq_none (by omega)) (by simpa using lookup)]
      rw [← Flat.finish_out, ← h.steps.packed]
      have input : Flat.pack (Control.inputs fn ((params fn.params args).reverse ++ rest)) =
          state (fn.params ++ fn.locals) first [] := by
        have length : (params fn.params args).reverse.length = fn.numParams := by
          simp [Function.numParams]
        rw [Control.inputs, ← length, List.take_left, List.reverse_reverse]
        simp only [Flat.pack, state, first, ws, Function.toLocals, Function.numParams,
          initial _ _ _ h.scalarLocals, params_placed]
      rw [input]
      have step := eval fuel st host []
      rw [List.append_nil, exec] at step
      rw [step]
      have len : (params fn.params args).reverse.length = fn.numParams := by simp [Function.numParams]
      simp only [finish, state, h.results, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, ← len, List.drop_left, List.cons_append, List.nil_append]
    · intro X b w base bp low ptr balance start text ct bound reserve active
      refine (active.zero ct h.space h.zero).bind ?_
      intro c t point
      obtain ⟨r, covers, backed⟩ := reserve
      refine (path ct bound ⟨r, fun j mem => covers j (covered_calls h.cover mem), backed⟩ point).bind ?_
      exact fun _ _ done => .done ⟨us, word.symm, done⟩

def Nested (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off t, im.entries[idx]? = some off ∧ fn.params.all scalar = true ∧ fn.results = [t] ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ args, ∃ y depth, Encodes t (bits y) y ∧ Source m i fn args y depth ∧
      Delivers m im e pos i fn off args (bits y)

theorem Composed.nested (h : Composed m im i fn) (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn)
    (children : Children m im e pos (fn.body ++ sites fn)) : Nested m im e pos i fn := by
  obtain ⟨reject, stop, size, space, checks, contract, mapped⟩ :=
    linkedFrame image same lookup h.here h.frame
  refine ⟨h.off, h.result, h.here, h.scalarParams, h.results, reject, ?_⟩
  intro args
  obtain ⟨y, d, enc, src, _⟩ := h.run lookup children args args
  refine ⟨y, d, enc, src, ?_⟩
  unfold Delivers
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro X a v base count sp bp low p q balance caller scratch setup reserve below depth vec policy paid room nonempty
  obtain ⟨z, _, _, second, path⟩ := h.run lookup children args scratch
  rw [Source.unique src second]
  exact path.invoke contract mapped checks space (Nat.le_add_right _ _)
    setup reserve (by omega) depth vec policy paid room nonempty

theorem Nested.provides (nested : Nested m im e pos i fn) (ordinary : im.verifyCall m i fn ≠ true) :
    Provides m im e pos i fn := by
  obtain ⟨off, u, atFn, _, result, _, runAll⟩ := nested
  intro target t dest results ws ps ts rest slot
  rw [dest] at atFn
  cases atFn
  rw [results] at result
  cases result
  obtain ⟨v, d, enc, src, run⟩ := runAll (fromSlot ws slot)
  exact ⟨v, d, enc, run.window ordinary, src.step rest⟩

#print axioms Composed.run
#print axioms Composed.nested
#print axioms Nested.provides

end LeanExe.X86.Native.Typed
