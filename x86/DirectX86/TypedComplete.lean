module

public import DirectX86.TypedLoopCheck

/-! Lift successful typed executions, including native back edges, to
the reservation and postcondition for a linked scalar entry. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

variable {lim : Depth}

theorem LoopBody.finishRun (h : LoopBody m im i fn) (lookup : m.funcs[i]? = some fn)
    (children : Ready m im e pos (fn.body ++ sites fn) lim) {args : Words} (scratch : Words)
    {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {rest : List Value}
    (limit : lim.allows fuel)
    (ends : run fuel m (m.imports.length+i) st ((params fn.params args).reverse ++ rest) host ≠ .OutOfFuel) :
    ∃ v, Encodes h.result (bits v) v ∧
      run fuel m (m.imports.length+i) st ((params fn.params args).reverse ++ rest) host =
        .Success (v :: rest) st ∧
      Finish m im e pos h.off fn.numParams h.n h.body (fn.body ++ sites fn)
        (Copy.placed scratch args fn.numParams) (bits v) lim (fn.numParams+fn.locals.length) := by
  let ws := Copy.placed scratch args fn.numParams
  let first := zeroLocals ws fn.numParams fn.locals.length
  have len : (params fn.params args).reverse.length = fn.numParams := by simp [Function.numParams]
  rw [run_def (f := fn) (List.getElem?_eq_none (by omega)) (by simpa using lookup),
    ← Flat.finish_out, ← h.steps.packed] at ends ⊢
  have input : Flat.pack (Control.inputs fn ((params fn.params args).reverse ++ rest)) =
      state (fn.params ++ fn.locals) first [] := by
    rw [Control.inputs, ← len, List.take_left, List.reverse_reverse]
    simp only [Flat.pack, state, first, ws, Function.toLocals, Function.numParams,
      initial _ _ _ h.scalarLocals, params_placed]
  rw [input] at ends ⊢
  have done : exec fuel m st (state (fn.params ++ fn.locals) first []) fn.body host ≠ .OutOfFuel := by
    intro bad
    rw [bad, finish] at ends
    exact ends rfl
  obtain ⟨us, vs, ok, _, eval, path⟩ := h.steps.run (e := e) (pos := pos) (lim := lim)
    (fun j f mem => children j f (covered_calls h.cover mem)) .nil limit done
  rw [h.out] at ok
  rw [h.stop, List.length_append] at path
  cases ok with
  | @cons _ _ v _ top tail =>
    cases tail
    have word : bits v = us (fn.numParams + fn.locals.length) := by
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top.word
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [word]
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top
    · rw [eval, finish]
      simp only [state, h.results, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, ← len, List.drop_left, List.cons_append, List.nil_append]
    · intro X b w base bp low ptr balance start text ct bound reserve active
      refine (active.zero ct h.space h.zero).bind ?_
      intro c t point
      obtain ⟨r, covers, backed⟩ := reserve
      refine (path ct bound ⟨r, fun j mem => covers j (covered_calls h.cover mem), backed⟩ point).bind ?_
      exact fun _ _ completed => .done ⟨us, word.symm, completed⟩

def AtDepth (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) (lim : Depth) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off t, im.entries[idx]? = some off ∧ fn.results = [t] ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {args : Words} {rest : List Value},
      lim.allows fuel →
      run fuel m idx st ((params fn.params args).reverse ++ rest) host ≠ .OutOfFuel →
      ∃ v, Encodes t (bits v) v ∧
        run fuel m idx st ((params fn.params args).reverse ++ rest) host = .Success (v :: rest) st ∧
        Delivers m im e pos i fn off args (bits v) lim

theorem LoopBody.atDepth (h : LoopBody m im i fn)
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (children : Ready m im e pos (fn.body ++ sites fn) lim) :
    AtDepth m im e pos i fn lim := by
  obtain ⟨reject, stop, size, space, checks, contract, mapped⟩ :=
    linkedFrame image same lookup h.here h.frame
  refine ⟨h.off, h.result, h.here, h.results, reject, ?_⟩
  intro α st host fuel args rest limit ends
  obtain ⟨v, enc, source, _⟩ := h.finishRun lookup children args limit ends
  refine ⟨v, enc, source, ?_⟩
  unfold Delivers
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro X a w base count sp bp low p q balance caller scratch setup reserve below depth vec policy paid room nonempty
  obtain ⟨u, _, actual, path⟩ := h.finishRun lookup children scratch limit ends
  have eq := (List.cons.inj (Result.Success.inj (source.symm.trans actual)).1).1
  subst u
  exact path.invoke contract mapped checks space (Nat.le_add_right _ _)
    setup reserve (by omega) depth vec policy paid room nonempty

#print axioms LoopBody.finishRun
#print axioms LoopBody.atDepth

end LeanExe.X86.Native.Typed
