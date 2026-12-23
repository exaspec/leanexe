module

public import DirectX86.BodyPass
public import DirectX86.Artifact

/-! Recover a definition in the actual generator run, before linking
the returned ELF. Both compiler branches have a successful type pass.
Only the stack branch emits the result of that pass as the body. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native

def initialBuilder (m : Wasm.Module) : Builder :=
  {labels := Array.replicate (m.imports.length + m.funcs.length) none}

def Origin (m : Wasm.Module) (depth i : Nat) (fn : Wasm.Function) (final : Builder) : Prop :=
  ∃ a c, (earlier m depth i).run (initialBuilder m) = .ok ((), a) ∧
    (later m depth i).run c = .ok ((), final) ∧
    let index := m.imports.length + i
    (compileFunction m index fn depth).run a = .ok ((), c) ∧
    ((selected m index fn.numParams = none ∧ StackBody m index fn depth a c) ∨
      ∃ t, selected m index fn.numParams = some t ∧ RegisterBody m index fn depth t a c)

theorem origin {m : Wasm.Module} {depth i : Nat} {fn : Wasm.Function} {b : Builder}
    (run : (generate m depth).run (initialBuilder m) = .ok ((), b))
    (lookup : m.funcs[i]? = some fn) : Origin m depth i fn b := by
  obtain ⟨a, c, early, body, late⟩ := function_pass run lookup
  refine ⟨a, c, early, late, body, ?_⟩
  cases sel : selected m (m.imports.length+i) fn.numParams with
  | none => exact .inl ⟨rfl, stack_body body sel⟩
  | some t => exact .inr ⟨t, rfl, register_body body sel⟩

theorem Object.compiled_origins {src obj : ByteArray} {m : Wasm.Module}
    (decoded : Wasm.Encoding.decode src = .ok m) (result : compileObject src = .ok obj) :
    ∃ im info b, compile m = .ok im ∧ describe m im = .ok info ∧ obj = elf im.code info ∧
      (generate m 4096).run (initialBuilder m) = .ok ((), b) ∧
      entryOffsets b (m.imports.length + m.funcs.length) = .ok im.entries ∧
      checkedLink b im.entries = .ok im.code ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧
      ∀ i fn, m.funcs[i]? = some fn → Origin m 4096 i fn b := by
  obtain ⟨im, info, built, desc, file, bytes, _⟩ := compiled_payload decoded result
  obtain ⟨b, gen, entries, linked⟩ := compile_link built
  exact ⟨im, info, b, built, desc, file, gen, entries, linked, bytes, fun _ _ => origin gen⟩

def bodyContext {α : Type} (m : Wasm.Module) (fn : Wasm.Function) (f : Frame)
    (env : Wasm.HostEnv α) (X : Setting) (fuel : Nat) : Context α :=
  ⟨m, f, 4095, [returnsTo f fn], [], env, fuel, X⟩

/-- With a balanced stage proved at the actual entry builder, the
remainder of compilation and the simulation use the same split.
The final linker input is unchanged. -/
theorem Origin.resume {m : Wasm.Module} {i : Nat} {fn : Wasm.Function} {b : Builder}
    (h : Origin m 4096 i fn b)
    (stack : selected m (m.imports.length+i) fn.numParams = none) :
    ∃ a marked f entered c after endStack checked,
      (earlier m 4096 i).run (initialBuilder m) = .ok ((), a) ∧
      (mark (m.imports.length+i)).run a = .ok ((), marked) ∧
      (enter fn).run marked = .ok (f, entered) ∧
      (sequence m f 4096 [returnsTo f fn] [] fn.body).run entered = .ok (endStack, after) ∧
      (checkEnd fn.results.reverse endStack).run after = .ok ((), checked) ∧
      (leave f).run checked = .ok ((), c) ∧
      (later m 4096 i).run c = .ok ((), b) ∧
      ∀ {α : Type} (env : Wasm.HostEnv α) X fuel p q d P Q,
        fn.body = p ++ q →
        Stage (bodyContext m fn f env X fuel) p entered d P Q →
        (sequence m f 4096 [returnsTo f fn] [] q).run d = .ok (endStack, after) ∧
        Simulates (bodyContext m fn f env X fuel) p P Q := by
  obtain ⟨a, c, early, late, run, _⟩ := h
  obtain ⟨marked, f, entered, after, endStack, checked, label, frame, body, valid, done⟩ :=
    stack_body run stack
  refine ⟨a, marked, f, entered, c, after, endStack, checked, early, label, frame, body,
    valid, done, late, ?_⟩
  intro α env X fuel p q d P Q eq stage
  rw [eq] at body
  exact ⟨(stage.resume q).symm.trans body, stage.run⟩

#print axioms origin
#print axioms Object.compiled_origins
#print axioms Origin.resume

end LeanExe.X86.Native
