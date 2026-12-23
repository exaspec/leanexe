module

public import DirectX86.ImportSegment

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

variable {hf : HostFn α} {decl : ImportDecl} {msg : String}

theorem returning (hit : e.m.imports[i]? = some decl) (found : e.h.env.funcs[i]? = some hf)
    (take : (l.values.take decl.params.length).reverse = args)
    (drop : l.values.drop decl.params.length = rest)
    (size : vs.length = decl.results.length)
    (answer : hf.invoke st args = .Return vs t) :
    Move e.m im (active c st l (.call i::prog) cs calls stack) [⟨i,st,args⟩]
      (active c t {l with values := vs ++ rest} prog cs calls stack) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have step := Step.callHostReturn (store := e.store st) (values := l.values)
    (params := l.params) (localValues := l.locals) (code := prog)
    (arity := c.view.frame.results.length) (remainder := []) (calls := calls) (controls := cs)
    (results := vs) (wasm := t) lt eq found (by rw [take]; exact answer)
  rw [drop,← size,List.take_length] at step
  rw [← callEffects (c := c) (st := st) (prog := prog) (cs := cs) (calls := calls) hit take]
  exact Move.step step

theorem failing (hit : e.m.imports[i]? = some decl) (found : e.h.env.funcs[i]? = some hf)
    (take : (l.values.take decl.params.length).reverse = args)
    (answer : hf.invoke st args = .Trap t msg) :
    Move e.m im (active c st l (.call i::prog) cs calls stack) [⟨i,st,args⟩]
      ⟨⟨.trapped (.host msg),e.store t⟩,current c stack⟩ := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← callEffects (c := c) (st := st) (prog := prog) (cs := cs) (calls := calls) hit take]
  exact Move.step (.callHostTrap lt eq found (by rw [take]; exact answer))

theorem Callers.imported
    (code : Emitted g c) (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (hit : e.m.imports[i]? = some decl)
    (site : calling c st i args {l with values := rest} prog cs child ⟨decl.params,decl.results⟩ y)
    (ok : e.good st) (types : typed args decl.params) (parts : l.values = args.reverse ++ rest) :
    Next g (active c st l (.call i::prog) cs calls stack) (work (.call i::prog) cs) y := by
  obtain ⟨hf,found,spec⟩ := e.resolves _ _ hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have valid := spec st args types ok.1 ok.2
  obtain ⟨take,drop⟩ := take_args types parts
  cases answer : hf.invoke st args with
  | Return vs t =>
    rw [answer] at valid
    obtain ⟨ty,good⟩ := show typed vs.reverse decl.results ∧ e.good t from valid
    have len : vs.length = decl.results.length := by simpa using ty.length
    refine Next.fitting (returning hit found take drop len answer) trail.fits
      (site.dispatch code trail lt found ?_)
    intro origin z back reply
    rw [answer] at reply
    refine (back.success good.2 ty reply (fun ne => False.elim (ne lt)) g.host).mono ?_
    intro w act
    rw [List.reverse_reverse] at act
    exact ⟨_,.running code trail act⟩
  | Trap t msg =>
    rw [answer] at valid
    have good : e.good t := valid
    refine Next.fitting (failing hit found take answer) trail.fits (site.dispatch code trail lt found ?_)
    intro origin z back reply
    rw [answer] at reply
    have nz := e.h.nonzero msg
    refine (back.failure good.2 nz reply g.host).bind (ys := []) ?_
    intro w bad
    rw [code.image] at bad
    refine (trail.unwind good.2 nz bad g.host).mono ?_
    exact fun _ done => ⟨0,.finished (out := .trapped (.host msg)) rfl ⟨_,rfl,done⟩⟩
  | Throw =>
    rw [answer] at valid
    contradiction

#print axioms Callers.imported

end LeanExe.X86.Execution.Sim
