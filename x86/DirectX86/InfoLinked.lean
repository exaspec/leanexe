module

public import DirectX86.InfoCall
public import DirectX86.TotalCall
public import DirectX86.Compiler
public import DirectX86.LinkedBodies

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open _root_.X86 _root_.X86.Demo Execution Execution.Sim Dispatch Link

variable {m : Wasm.Module} {im : Image} {c : Contents} {src : ByteArray} {o e : Disk}

structure Program (m : Wasm.Module) (im : Image) (c : Contents) : Prop where
  valid : Wasm.Encoding.Spec.Validity.Module m
  desc : Describes m im c
  fits : c.Fits
  body : Implements m im

def Linked (m : Wasm.Module) (o e : Disk) :=
  ∃ pos data c, locate o e .code = some pos ∧ locate o e .info = some data ∧
    (linkedImage o e).code.data.toList = e.bytes pos (o.length 1) ∧
    read.run (e.bytes data (o.length 2)) = .ok (c, []) ∧ Program m (linkedImage o e) c

theorem linked (files : Artifacts src m o e) (size : o.size < 2^64)
    (v : Wasm.Encoding.Spec.Validity.Module m) (built : compileObject src = .ok o.contents)
    (rules : BodyRules m (linkedImage o e)) : Linked m o e := by
  obtain ⟨code, pos, data, info, lx, ro, text, desc, raw⟩ := files.linkedImage_of_compile size built
  have extent {b : ByteArray} {j addr : Nat}
      (same : b.data.toList = e.bytes addr (o.length j)) : b.size < 256^8 := by
    have len := congrArg List.length same
    simp only [Array.length_toList, Disk.bytes, List.length_map, List.length_range] at len
    rw [ByteArray.size, len]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨c, parsed, describes, fits⟩ := read_describe v code desc (extent text) (extent raw)
  rw [raw] at parsed
  exact ⟨pos, data, c, lx, ro, text, parsed, v, describes, fits,
    Sim.linked files size v built rules⟩

theorem linked_fixed (files : Artifacts src m o e) (size : o.size < 2^64)
    (v : Wasm.Encoding.Spec.Validity.Module m) (built : compileObject src = .ok o.contents)
    (all : Syntax.Checked m fixedWidth) : Linked m o e :=
  linked files size v built (BodyRules.of_casts fun same => .checked (same.symm ▸ all))

theorem linked_of_casts (files : Artifacts src m o e) (size : o.size < 2^64)
    (v : Wasm.Encoding.Spec.Validity.Module m) (built : compileObject src = .ok o.contents)
    (promote : ∀ x, Wasm.f64PromoteF32 x = SSE.promote x)
    (demote : ∀ x, Wasm.f32DemoteF64 x = SSE.demote x) : Linked m o e :=
  linked files size v built (BodyRules.of_casts fun _ => ⟨fun _ => promote, fun _ => demote⟩)

theorem Program.invoke (p : Program m im c) {α : Type} {X : Setting} {s : Site} {x : Machine}
    {h : Host α} {z : α} {args : List Wasm.Value} {name : String} {idx : Nat}
    (exported : m.findExport name = some idx)
    (resolved : h.resolved m) (stable : h.stable X) (response : h.responsive m im X)
    (call : Caller m im X s h z args x)
    (reserved : Reserved m im s h.env idx (initial m z) args) :
    functionIndex c.exports name.toUTF8.data.toList = some idx ∧
    ∃ f t, c.functions[idx]? = some f ∧ im.entries[idx]? = some f.entry ∧
      Execution.signature m idx = some t ∧ Tags t.params f.params ∧ Tags t.results f.results ∧
      (typed args t.params →
      max f.params.length f.results.length ≤ s.count →
        ∃ start, beginCall m im h.env idx (initial m z) args start ∧
          (∀ fuel, Corresponds m im start (Wasm.run fuel m idx (initial m z) args.reverse h.env)) ∧
          Simulation m im X s h (c.enter s f x) start ∧
          Behavior m im X s h (c.enter s f x) start idx (initial m z) args) := by
  obtain ⟨found, f, atF, ident⟩ := p.desc.find p.valid exported
  obtain ⟨ps, rs, native, params, results⟩ := ident.2
  have sig := (Native.Interval.signature_of_native native).1
  refine ⟨found, f, ⟨ps, rs⟩, atF, ident.1, sig, params, results, ?_⟩
  intro argsOK space
  have ready := p.desc.start p.valid p.fits ident ⟨_, sig, argsOK⟩ space stable call
  exact Implements.total p.body p.valid resolved stable response ready ⟨_, ident.1, rfl⟩ reserved

#print axioms linked_fixed
#print axioms linked_of_casts
#print axioms Program.invoke

end LeanExe.X86.Native.Object.Info
