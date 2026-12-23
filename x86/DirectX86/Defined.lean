module

public import DirectX86.ImportRun
public import DirectX86.Origin

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {i j : Nat} {fn : Function}
    {X : _root_.X86.Demo.Setting} {s : Site} {x : Machine} {h : Host α} {st : Store α}
    {args : List Value}

def definedStart (m : Module) (im : Native.Image) (h : Host α) (i : Nat) (fn : Function)
    (st : Store α) (args : List Value) : Source α :=
  ⟨⟨.running ⟨fn.toLocals args, fn.body, fn.results.length, [], [], []⟩,
    machineStore m h.env st⟩, [allocate m im i]⟩

theorem Prepared.defined (call : Prepared m im i X s args st x.a x.v)
    (internal : m.imports.length ≤ i) :
    ∃ j fn, i = m.imports.length + j ∧ m.funcs[j]? = some fn ∧ typed args fn.params ∧
      max fn.params.length fn.results.length ≤ s.count := by
  obtain ⟨t, sig, ty, length⟩ := call.fits
  simp only [signature, Nat.not_lt_of_ge internal, ↓reduceIte] at sig
  cases eq : m.funcs[i-m.imports.length]? with
  | none => simp [eq] at sig
  | some f =>
    rw [eq] at sig
    have := Option.some.inj sig
    subst t
    exact ⟨i-m.imports.length, f, by omega, eq, ty, length⟩

theorem begin_defined (found : m.funcs[j]? = some fn) (ty : typed args fn.params) :
    beginCall m im h.env (m.imports.length+j) st args
      (definedStart m im h (m.imports.length+j) fn st args) := by
  have len : args.reverse.length = fn.numParams := by simpa [Function.numParams] using ty.length
  refine ⟨?_, rfl⟩
  simp only [definedStart, machineStore, initConfig, Nat.not_lt_of_ge (Nat.le_add_right _ _),
    ↓reduceIte, Nat.add_sub_cancel_left, found, ← len, List.take_length, List.reverse_reverse,
    List.drop_length]

/-- The generator run and its split at each definition share the same final builder. -/
structure Generated (m : Module) (im : Native.Image) (b : Native.Builder) : Prop where
  valid : Encoding.Spec.Validity.Module m
  built : Native.compile m = .ok im
  emitted : (Native.generate m 4096).run (Native.initialBuilder m) = .ok ((), b)
  table : Native.entryOffsets b (m.imports.length + m.funcs.length) = .ok im.entries
  link : Native.checkedLink b im.entries = .ok im.code
  origin : ∀ j f, m.funcs[j]? = some f → Native.Origin m 4096 j f b

def DefinedCorrect (m : Module) (im : Native.Image) (j : Nat) (fn : Function) : Prop :=
  ∀ {world : Type} (h : Host world) X s x st args,
    h.resolved m → h.stable X → h.responsive m im X →
    Start m im X s h (m.imports.length+j) st args x →
    (∃ off, im.entries[m.imports.length+j]? = some off ∧ x.a.rip = Dispatch.pc s.code off) →
    typed args fn.params → Reserved m im s h.env (m.imports.length+j) st args →
    let a := definedStart m im h (m.imports.length+j) fn st args
    (∀ fuel, Corresponds m im a (run fuel m (m.imports.length+j) st args.reverse h.env)) ∧
      Simulation m im X s h x a

theorem beginCall.unique {a b : Source α} {env : HostEnv α}
    (left : beginCall m im env i st args a) (right : beginCall m im env i st args b) : a = b := by
  obtain ⟨ac, as⟩ := a
  obtain ⟨bc, bs⟩ := b
  obtain ⟨rfl, rfl⟩ : ac = bc ∧ as = bs :=
    ⟨Except.ok.inj (left.1.symm.trans right.1), left.2.trans right.2.symm⟩
  rfl

theorem defined_of_correctAt (found : m.funcs[j]? = some fn)
    (all : ∀ {world : Type} (h : Host world) X s x st args,
      h.resolved m → h.stable X → h.responsive m im X →
      Start m im X s h (m.imports.length+j) st args x →
      (∃ off, im.entries[m.imports.length+j]? = some off ∧ x.a.rip = Dispatch.pc s.code off) →
      Reserved m im s h.env (m.imports.length+j) st args →
      CorrectAt m im X s h x (m.imports.length+j) st args) : DefinedCorrect m im j fn := by
  intro α h X s x st args resolved stable responsive start rip ty reserve
  obtain ⟨a, entry, fuel, sim⟩ := all h X s x st args resolved stable responsive start rip reserve
  have eq := entry.unique (begin_defined (h := h) found ty)
  subst a
  exact ⟨fuel, sim⟩

theorem implements_of_defined (built : Native.compile m = .ok im)
    (defs : ∀ j f, m.funcs[j]? = some f → DefinedCorrect m im j f) : Implements m im := by
  intro α h X s x i st args resolved stable responsive start rip reserve
  by_cases imported : i < m.imports.length
  · exact correct_import built resolved responsive start rip imported
  obtain ⟨j, f, rfl, found, ty, _⟩ := Prepared.defined (x := x) start.1 (Nat.le_of_not_gt imported)
  exact ⟨_, begin_defined found ty, defs j f found h X s x st args resolved stable responsive start rip ty reserve⟩

theorem compiler_of_defined
    (defs : ∀ {m im b}, Generated m im b → ∀ j f, m.funcs[j]? = some f → DefinedCorrect m im j f) :
    CompilerCorrect := by
  intro src obj m valid decoded compiled
  obtain ⟨im, info, b, built, desc, file, emit, table, link, text, origins⟩ :=
    Native.Object.compiled_origins decoded compiled
  exact ⟨im, info, built, desc, file, text,
    implements_of_defined built (defs (b := b) ⟨valid, built, emit, table, link, origins⟩)⟩

#print axioms begin_defined
#print axioms compiler_of_defined

end LeanExe.X86.Execution
