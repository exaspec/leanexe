module

public import TestSupport.FftVector.SingleSpec

@[expose] public section

/-! A call performs the permutation and paired stages, then the last stage. -/

namespace FftVector.Single

open Wasm LeanExe.ProofKit.Memory Library.Numerics.Fourier

def invoke (back : Bool) : Program :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 2,
   .localGet 0, .localGet 4, .localGet 2, .call (finishId back)]

def entry (back : Bool) : Wasm.Function :=
  { params := transform.params
    locals := if back then inverse.locals else []
    body := (if back then preProcess else []) ++ invoke back
    typeIdx := some 1 }

def runId (back : Bool) := if back then 6 else 5

def program (step : Wasm.Function) : Wasm.Module :=
  { both step with
    funcs := [step, stages, transform, finish false, finish true, entry false, entry true]
    exports := [{name := "fft", funcIdx := 5}, {name := "ifft", funcIdx := 6}] }

def vector := program butterfly
def scalar := program Scalar.butterfly

theorem vectorStages : HasStages vector := ⟨vector_code rfl rfl, rfl⟩
theorem scalarStages : HasStages scalar := ⟨Scalar.compatible rfl rfl, rfl⟩

def Result (A : Plan) (back : Bool) (x : Array Float) (s last : Store α) (vs : List Value) :=
  Frame A.toLayout s last ∧ Installed A last ∧ Output A last (result back x) ∧
    vs = [] ∧ Accurate A back x

variable {α : Type} {s : Store α} {env : HostEnv α} {A : Plan} {x : Array Float}
  {m : Module} {back : Bool} {Q : Assertion α} {step : Wasm.Function}

theorem wp_start (h : FitsPlan A) (fit : Fits A x) (input : Loaded A s x)
    (next : ∀ st r, Frame A.toLayout s st → Loaded A st (prepare back x) →
      wp m (invoke back) Q st ⟨A.args, r, []⟩ env) :
    wp m (entry back).body Q s ((entry back).toLocals A.args) env := by
  cases back
  · exact next s [] (WritesRange.refl _ _ _) input
  · unfold Plan.args
    apply wp_preProcess
    rw [A.cap_eq]
    apply wp_walk input.1 (fit.maps (by decide)) (fit.maps (by decide))
    intro st frame ready
    exact next st _ frame ⟨ready, input.2.keep h frame h.base⟩

theorem wp_calls {post : Store α → List Value → Prop} {P : Store α → Store α → List Value → Prop}
    {r : List Value} (run : Runs false env m 2 s A.args.reverse post)
    (second : ∀ st vs, post st vs → vs = [] ∧
      Runs false env m (finishId back) st (arguments (u A.base) A.stop A.len).reverse (P st))
    (done : ∀ st last vs, post st [] → P st last vs →
      Q (.Fallthrough last ⟨A.args, r, vs⟩)) :
    wp m (invoke back) Q s ⟨A.args, r, []⟩ env := by
  simp [invoke, Plan.args, args5]
  refine wp_call_tw run.terminatesWith ?_
  intro st vs ready
  obtain ⟨rfl, finishRun⟩ := second st vs ready
  simp
  apply wp_call_tw finishRun.terminatesWith
  intro last out fin
  exact wp_nil.mpr (done st last out ready fin)

theorem execute (code : HasStages (program step)) (h : FitsPlan A) (fit : Fits A x)
    (input : Loaded A s x) (env : HostEnv α) (back : Bool) :
    Runs false env (program step) (runId back) s A.args.reverse (Result A back x s) := by
  have fn : (program step).funcs[runId back]? = some (entry back) := by cases back <;> rfl
  have lastFn : (program step).funcs[finishId back]? = some (finish back) := by cases back <;> rfl
  apply Runs.of_wp_entry_for (f := entry back) (by simpa [code.imports] using fn) _ (by simp [code.imports])
  show wp (program step) (entry back).body _ s ((entry back).toLocals A.args) env
  apply wp_start h fit input
  intro st r pre ready
  apply wp_calls (P := fun mid last vs =>
    Frame A.toLayout mid last ∧ Output A last (result back x) ∧ vs = [])
    (transform_core code rfl env ready.1)
  · rintro mid vs ⟨frame, pair, rfl⟩
    exact ⟨rfl, finish_at code.imports lastFn h pair.1
      (ready.2.keep h frame h.base) (fit.combines back)⟩
  · rintro mid last vs ⟨frame, pair, _⟩ ⟨post, out, rfl⟩
    have same := (pre.trans frame).trans post
    have data := h.base
    have fitMem : A.base + 32 * 2 ^ A.m ≤ last.mem.pages * 65536 := by
      have coeff := (input.2 0 (by positivity)).room
      rw [(h.index (show 0 < 2 ^ A.m by positivity)).1] at coeff
      rw [same.2.1]
      omega
    exact ⟨same, ⟨⟨fitMem, table_keep pair.2.1 post, Plan.preserved pair.2.2 post⟩,
      input.2.keep h same h.base⟩, out, rfl, fit.accurate back⟩

end FftVector.Single
