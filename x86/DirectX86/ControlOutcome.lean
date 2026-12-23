module

public import DirectX86.ControlRoute
public import DirectX86.ControlInitialize

/-! Close a path through a structured body using the concrete source
invocation. The source determines which calls and branches are taken. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

theorem Delivers.finish {lim : Depth} {m : Module} {im : Native.Image} {e : Disk} {pos entry k n i fuel : Nat}
    {body : List UInt8} {calls : Program} {fn : Function} {args scratch : Words} {y : UInt64}
    {α : Type} {st : Store α} {host : HostEnv α}
    (path : Delivers m im e pos entry k k n body (15*k) (15*k+body.length) [] fn.body calls lim) (limit : lim.allows fuel)
    (lookup : m.funcs[i]? = some fn)
    (params : fn.params = List.replicate k .i64) (locals : fn.locals = [])
    (results : fn.results = [.i64])
    (source : run fuel m (m.imports.length+i) st (arguments k args).reverse host =
      .Success [.i64 y] st) :
    Finish m im e pos entry k n body calls (Copy.placed scratch args k) y lim := by
  let ws := Copy.placed scratch args k
  have len : fn.numParams = (arguments k args).reverse.length := by
    simp [Function.numParams, params, arguments]
  have input : inputs fn (arguments k args).reverse = frame k 0 ws := by
    simp only [inputs, len, List.take_length, List.reverse_reverse, Function.toLocals,
      locals, List.map_nil, frame, Linear.values, ws, arguments_placed]
  rw [run_def (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup),
    input] at source
  have ends : exec fuel m st (frame k 0 ws) fn.body host ≠ .OutOfFuel := by
    intro h
    rw [h] at source
    contradiction
  intro X b w base bp low p balance start text ct bound av init
  let l : Placement := ⟨X,b,w,base,bp,low,p,balance⟩
  refine (path (L := l) limit ⟨ct, bound⟩ av init ends).bind ?_
  intro d z post
  obtain ⟨us, final, atEnd⟩ := post
  generalize exec fuel m st (frame k 0 ws) fn.body host = out at final atEnd source
  cases final
  case' branch j h => cases h
  all_goals
    simp only [Control.finish, frame, Linear.values, results, len, List.drop_length,
      List.append_nil, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
      Result.Success.injEq, List.cons.injEq, Value.i64.injEq] at source
    exact .done ⟨us, source.1.1, atEnd⟩

theorem Motion.finish {lim : Depth} {m : Module} {im : Native.Image} {e : Disk} {pos entry k n i fuel : Nat}
    {body : List UInt8} {calls : Program} {fn : Function} {args scratch : Words} {y : UInt64}
    {α : Type} {st : Store α} {host : HostEnv α}
    (path : Motion m im e pos entry k k n body (15*k) (15*k+body.length) 1 fn.body calls lim) (limit : lim.allows fuel)
    (lookup : m.funcs[i]? = some fn)
    (params : fn.params = List.replicate k .i64) (locals : fn.locals = [])
    (results : fn.results = [.i64])
    (source : run fuel m (m.imports.length+i) st (arguments k args).reverse host =
      .Success [.i64 y] st) :
    Finish m im e pos entry k n body calls (Copy.placed scratch args k) y lim :=
  Delivers.finish path.delivers limit lookup params locals results source

#print axioms Motion.finish
theorem Delivers.packed {lim : Depth} {m : Module} {im : Native.Image} {e : Disk}
    {pos entry n i fuel : Nat} {body : List UInt8} {calls : Program} {fn : Function}
    {args scratch : Words} {y : UInt64} {α : Type} {st : Store α} {host : HostEnv α}
    (path : Delivers m im e pos entry fn.numParams (fn.numParams+fn.locals.length) n body
      (localStart fn.numParams fn.locals.length) (15*fn.numParams+body.length) [] fn.body calls lim)
    (limit : lim.allows fuel) (lookup : m.funcs[i]? = some fn)
    (locals : fn.locals = List.replicate fn.locals.length .i64) (uniform : Flat.Uniform fn.body)
    (results : fn.results = [.i64])
    (zeros : checkZero (Copy.window fn.numParams body (fn.numParams+fn.locals.length))
      fn.numParams fn.locals.length = true)
    (space : fn.numParams+fn.locals.length ≤ n)
    (source : run fuel m (m.imports.length+i) st (arguments fn.numParams args).reverse host =
      .Success [.i64 y] st) :
    Finish m im e pos entry fn.numParams n body calls (Copy.placed scratch args fn.numParams)
      y lim (fn.numParams+fn.locals.length) := by
  let k := fn.numParams
  let r := k+fn.locals.length
  let ws := Copy.placed scratch args k
  let us := zeroLocals ws k fn.locals.length
  have eq := packed_run (fuel := fuel) (host := host) (st := st) lookup locals uniform ws []
  simp only [List.append_nil, ws, k, arguments_placed] at eq
  rw [eq] at source
  have ends : exec fuel m st (frame r 0 us) fn.body host ≠ .OutOfFuel := by
    intro h
    rw [h] at source
    contradiction
  intro X b w base bp low p balance start text ct bound av init
  let l : Placement := ⟨X,b,w,base,bp,low,p,balance⟩
  refine (Active.zero init ct space zeros).bind ?_
  intro c u ready
  refine (path (L := l) limit ⟨ct, bound⟩ av ready ends).bind ?_
  intro d z post
  obtain ⟨vs, final, atEnd⟩ := post
  generalize exec fuel m st (frame r 0 us) fn.body host = out at final atEnd source
  cases final
  case' branch j h => cases h
  all_goals
    simp [Control.finish, frame, Linear.values, results, arguments] at source
    exact .done ⟨vs, source, atEnd⟩

#print axioms Delivers.packed

#print axioms Delivers.finish

end LeanExe.X86.Native.Control
