module

public import DirectX86.ControlParse
public import DirectX86.TypedLoop
public import DirectX86.ControlExecution
public import DirectX86.ControlCertified
public import DirectX86.ControlCycle

/-! A single executable check for every definition. Use a total proof
when available. Otherwise recover a decomposition of the source and
check it against the actual installed frame and branch destinations. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native
open LeanExe.X86.Link

def Image.dynamic (im : Image) (idx : Nat) (fn : Function) : Bool :=
  let k := fn.params.length
  match Control.parse 64 fn.body with
  | none => false
  | some split =>
    decide (fn.params = List.replicate k .i64) && fn.locals.isEmpty &&
      decide (fn.results = [.i64]) &&
      Dynamic.validate im.code im.entries idx k split.main split.rest

/-- An inlined call already has a total rule. Out-of-line calls use
the stronger stack reservation for a second native frame. -/
def Image.nested (im : Image) (m : Module) (i : Nat) (fn : Function) : Bool :=
  (Control.callParts fn.body).isSome && !im.verifyCall m i fn

def multiple (fn : Function) : Bool :=
  match Control.callParts fn.body with
  | none => false
  | some s => (Control.callParts s.post).isSome

/-- Use the full reservation rule for multiple calls and for a child
with register temporaries below the ordinary frame. -/
def needsSeries (m : Module) (fn : Function) : Bool :=
  multiple fn || match Control.callParts fn.body with
    | none => false
    | some s => match m.funcs[s.idx-m.imports.length]? with
      | none => false
      | some child => child.numParams == 0 || (selected m s.idx child.numParams).isSome ||
          (Control.callParts child.body).isSome

/-- A straight-line caller of a looping function can no longer use
the total call rule. Propagate this choice through intermediate wrappers.
Only the choice of proof depends on this computation. -/
def Control.usesRoute (m : Module) (fn : Function) : Bool :=
  if !fn.locals.isEmpty || Control.combined fn then true
  else if !(Control.callParts fn.body).isSome then false
  else
    let structured := fun (f : Function) => !f.locals.isEmpty || match Control.parse 64 f.body with
      | none => false
      | some s => s.structured
    let direct := fun (prev : List Bool) (f : Function) => f.body.any fun op => match op with
      | .call idx => prev[idx-m.imports.length]?.getD false
      | _ => false
    let nodes := m.funcs.map structured
    let reached := (List.range m.funcs.length).foldl (fun prev _ =>
      m.funcs.zipIdx.map fun (f,i) => nodes[i]?.getD false || direct prev f) nodes
    direct reached fn

/-- Classification only. A word function may have typed operations hidden
inside an arm. Keep actual transfers on the control-flow path. -/
def Typed.anyNested (test : Instruction → Bool) : Nat → Program → Bool
  | 0, _ => false
  | d+1, p => p.any fun op => match op with
    | .block _ _ b _ _ | .loop _ _ b _ _ => Typed.anyNested test d b
    | .iff _ _ a b _ _ => Typed.anyNested test d a || Typed.anyNested test d b
    | _ => test op

def Typed.mixed (fn : Function) : Bool :=
  !(fn.params.all (· == .i64) && fn.locals.all (· == .i64) && fn.results == [.i64]) ||
    (Typed.anyNested Control.scalarOp 4096 fn.body && !Typed.anyNested (fun op => match op with
      | .br .. | .br_if .. | .ret | .call .. => true
      | _ => false) 4096 fn.body)

def Typed.calls (fn : Function) : Bool := Control.hasCalls (fn.body ++ Control.sites fn)

/-- Select a typed calling convention through intermediate word wrappers
when a direct callee has a mixed signature. -/
def Typed.useScalar (m : Module) (fn : Function) : Bool :=
  if Typed.mixed fn then true
  else if !Typed.calls fn then false
  else
    let direct (prev : List Bool) (f : Function) := (f.body ++ Control.sites f).any fun op => match op with
      | .call idx => prev[idx-m.imports.length]?.getD false
      | _ => false
    let initial := m.funcs.map fun f =>
      !(f.params.all (· == .i64) && f.locals.all (· == .i64) && f.results == [.i64])
    let reached := (List.range m.funcs.length).foldl (fun prev _ =>
      m.funcs.zipIdx.map fun (f,i) => initial[i]?.getD false || direct prev f) initial
    direct reached fn

def Typed.transfers (fn : Function) : Bool :=
  Typed.anyNested (fun op => match op with
    | .br .. | .br_if .. | .ret => true
    | _ => false) 4096 fn.body

/-- A call into a cycle or a possibly looping descendant needs the
source fuel to bound the recursive stack reservation. -/
def Typed.needsDepth (m : Module) (fn : Function) : Bool :=
  if !Typed.calls fn then false
  else
    let edges := m.funcs.map fun f => f.body ++ Control.sites f
    let plain := m.funcs.map fun f => !Typed.transfers f
    let proven := (List.range m.funcs.length).foldl (fun prev _ =>
      edges.zipIdx.map fun (p,j) => plain[j]?.getD false && Control.dependencies m prev p) []
    !Control.dependencies m proven (fn.body ++ Control.sites fn)

def Image.contract (im : Image) (m : Module) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  if Typed.useScalar m fn && !im.verifyCall m i fn then
    if Typed.needsDepth m fn then ∀ d, Typed.OnSuccess m im e pos i fn (.limit d)
    else if Typed.transfers fn then Typed.OnSuccess m im e pos i fn
    else if Typed.calls fn then Typed.Nested m im e pos i fn else Typed.Call m im e pos i fn
  else if Control.recursive m fn && !im.verifyCall m i fn then
    ∀ d, MovingCalls m im e pos i fn (.limit d)
  else if Control.usesRoute m fn && !im.verifyCall m i fn then MovingCalls m im e pos i fn
  else if im.nested m i fn then
    if needsSeries m fn then ManyCalls m im e pos i fn else OutOfLine m im e pos i fn
  else Execution m im.code im.entries e pos i fn

def Image.fallback (im : Image) (m : Module) (i : Nat) (fn : Function) : Bool :=
  if Typed.useScalar m fn then
    if Typed.needsDepth m fn then Typed.recursiveCheck m im i fn
    else if Typed.transfers fn then Typed.loops m im i fn
    else if Typed.calls fn then Typed.linkedCalls m im i fn else (Typed.inspect m im i fn).isSome
  else if Control.recursive m fn then Control.allBodies m im
  else if Control.usesRoute m fn then (Control.routed m im i fn).isSome
  else if (Control.callParts fn.body).isSome then
    if needsSeries m fn then Control.linked m im i fn else (Control.plan m im i fn).isSome
  else im.dynamic (m.imports.length+i) fn

def Image.checkExecution (im : Image) (m : Module) : Bool :=
  m.imports.isEmpty && m.funcs.zipIdx.all fun (fn, i) =>
    im.verifyCall m i fn || im.fallback m i fn

theorem Image.checkExecution_iff {m : Module} {im : Image} :
    im.checkExecution m = true ↔ m.imports = [] ∧
      ∀ i fn, m.funcs[i]? = some fn →
        im.verifyCall m i fn = true ∨ im.fallback m i fn = true := by
  rw [checkExecution, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun all i fn h => ?_, ?_⟩
  · exact Bool.or_eq_true_iff.mp (all (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr h))
  · rintro each ⟨fn, i⟩ mem
    exact Bool.or_eq_true_iff.mpr (each i fn (List.mk_mem_zipIdx_iff_getElem?.mp mem))

theorem Image.executions {m : Module} {im : Image} {e : Disk} {code : Nat}
    (image : compile m = .ok im) (ok : im.checkExecution m = true)
    (same : im.code.data.toList = e.bytes code im.code.size) :
    ∀ i fn, m.funcs[i]? = some fn → im.contract m e code i fn := by
  intro i fn lookup
  by_cases total : im.verifyCall m i fn = true
  · simp only [contract, nested, total, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    exact (Image.call image same lookup total).execution
  have stack : selected m (m.imports.length+i) fn.numParams = none := by
    cases sel : selected m (m.imports.length+i) fn.numParams with
    | none => rfl
    | some t => simp [verifyCall, hasCallProof, sel] at total
  have valid := ((checkExecution_iff.mp ok).2 i fn lookup).resolve_left total
  by_cases mixed : Typed.useScalar m fn = true
  · rw [fallback, ite_eq_left mixed] at valid
    simp only [contract, mixed, Bool.eq_false_iff.mpr total, Bool.not_false, Bool.and_self,
      ↓reduceIte]
    by_cases bounded : Typed.needsDepth m fn = true
    · rw [ite_eq_left bounded] at valid ⊢
      exact fun d => (Typed.recursiveCheck_ok image same lookup valid d).onSuccess
    rw [ite_eq_right bounded] at valid ⊢
    by_cases jump : Typed.transfers fn = true
    · rw [ite_eq_left jump] at valid ⊢
      exact Typed.loops_ok image same lookup valid
    rw [ite_eq_right jump] at valid ⊢
    split at valid
    · rw [ite_eq_left (by assumption)]
      exact Typed.linkedCalls_ok image same lookup valid
    · rw [ite_eq_right (by assumption)]
      exact (Option.get _ valid).call image same lookup
  have words := Bool.eq_false_iff.mpr mixed
  rw [fallback, ite_eq_right mixed] at valid
  by_cases cycle : Control.recursive m fn = true
  · rw [ite_eq_left cycle] at valid
    simp only [contract, words, Bool.false_and, Bool.false_eq_true, cycle, Bool.eq_false_iff.mpr total, Bool.not_false, Bool.and_self,
      ↓reduceIte]
    exact Control.recursiveCalls image same lookup total valid
  rw [ite_eq_right cycle] at valid
  simp only [contract, words, Bool.eq_false_iff.mpr cycle, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases moving : Control.usesRoute m fn = true
  · rw [ite_eq_left moving] at valid
    simp only [moving, Bool.eq_false_iff.mpr total, Bool.not_false, Bool.and_self,
      ↓reduceIte]
    exact movingCalls image same lookup valid
  rw [ite_eq_right moving] at valid
  simp only [Bool.eq_false_iff.mpr moving, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases call : (Control.callParts fn.body).isSome = true
  · simp only [call, ↓reduceIte] at valid
    simp only [nested, call, Bool.eq_false_iff.mpr total, Bool.not_false,
      Bool.and_self, ↓reduceIte]
    by_cases more : needsSeries m fn = true
    · rw [ite_eq_left more] at valid ⊢
      exact Control.linked_ok image same lookup valid
    · rw [ite_eq_right more] at valid ⊢
      exact outOfLine image same lookup (Option.get _ valid)
  rw [ite_eq_right call] at valid
  simp only [nested, Bool.eq_false_iff.mpr call, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  unfold dynamic at valid
  dsimp only at valid
  split at valid <;> try contradiction
  rename_i split parsed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at valid
  obtain ⟨⟨⟨params, locals⟩, results⟩, checks⟩ := valid
  exact (Dynamic.valid image same lookup params locals results split.eq checks).execution stack

#print axioms Image.checkExecution_iff
#print axioms Image.executions

end LeanExe.X86.Native
