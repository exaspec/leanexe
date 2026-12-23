module

public import DirectX86.FixedExpression

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

variable {S : List Sig} {params : List Ty} {result : Ty} {p q : List Wasm.Function}

def Bodies (fs : List Wasm.Function) := ∀ f ∈ fs, Code f.body

theorem Bodies.append (first : Bodies p) (rest : Bodies q) : Bodies (p ++ q) := by
  intro f h
  exact (List.mem_append.mp h).elim (first f) (rest f)

theorem single {f : Wasm.Function} (ok : Code f.body) : Bodies [f] := by
  rintro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ok

theorem indexed {α : Type} (xs : List α) (f : Nat → α → Wasm.Function)
    (ok : ∀ i x, Code (f i x).body) : Bodies (xs.mapIdx f) := by
  intro g member
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
  rw [List.getElem_mapIdx]
  exact ok ..

@[x86_code] theorem guard : Code guardCode := ⟨2,rfl⟩

theorem body (modes : List Mode) (v : Expr S params result) (depth : Bool)
    (typeIdx : Nat) (pool : Bytes.LiteralPool) :
    Code (bodyFunction modes v depth typeIdx pool).body := by
  simp only [bodyFunction, x86_code]

theorem tailBody (f : TailFunc S) (typeIdx : Nat) (pool : Bytes.LiteralPool) :
    Code (f.function typeIdx pool).body := by
  simp only [TailFunc.function, x86_code]

theorem functions (prog : Prog S) (pool : Bytes.LiteralPool) :
    Bodies (prog.functions (pool := pool)) := by
  induction prog with
  | nil => exact fun _ h => nomatch h
  | cons f _ _ _ rest ih => exact ih.append (single (body ..))
  | consRec f rest ih => exact ih.append (single (body ..))
  | consTail f _ _ _ rest ih => exact ih.append (single (tailBody ..))

theorem entries (prog : Prog S) (n : Nat) : Bodies (prog.entries n) := by
  unfold Prog.entries
  apply indexed
  rintro i ⟨idx,ps,r⟩
  simp only [entryFunction, x86_code]
  exact each fun x => simple rfl rfl

theorem wrapper (addrs : List UInt64) (types : List Ty) (r : Ty) (depth : Bool) (i j : Nat) :
    Code (wrapperFunction addrs types r depth i j).body := by
  simp only [wrapperFunction, x86_code]
  exact ⟨each fun _ => simple rfl rfl, each fun _ => simple rfl rfl⟩

theorem runtime : Bodies [LeanExe.Runtime.allocFunction 0,LeanExe.Runtime.releaseFunction 1] := by
  intro fn member
  rcases List.mem_cons.mp member with rfl|member
  · exact ⟨16,rfl⟩
  · obtain rfl := List.mem_singleton.mp member
    exact ⟨16,rfl⟩

theorem pure (prog : Prog S) (tables : List (Array UInt64))
    (wrappers : List (Wrapper S tables.length)) (pool : Bytes.LiteralPool) (minPages : Nat) :
    Syntax.Checked (compileWith prog tables wrappers pool minPages) fixedWidth := by
  refine ((runtime.append (functions prog pool)).append (entries prog S.length)).append ?_
  exact indexed wrappers _ (fun _ _ => wrapper ..)

#print axioms runtime
#print axioms pure

end LeanExe.X86.Execution.Sim.Fixed
