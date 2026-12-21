module

public import DirectX86.EntryCharge
public import DirectX86.Regions
public import DirectX86.ImportProof

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {a : IntRegs} {x y z : Machine} {h : Host α} {st : Wasm.Store α} {i : Nat}
    {args : List Wasm.Value} {f : Wasm.HostFn α}

structure Delivered (x y : Machine) : Prop where
  memory : y.v = x.v
  saved : Retains x.a y.a
  instanceSave : y.a.gpr.get .r12 = x.a.gpr.get .r12
  vectorSave : y.a.gpr.get .r13 = x.a.gpr.get .r13

theorem Delivered.retain (d : Delivered x y)
    {code values} (ret : Returned m im X s h y st code values z) :
    Returned m im X s h x st code values z := by
  refine { ret with
    retained := d.saved.trans ret.retained
    instanceSave := ret.instanceSave.trans d.instanceSave
    vectorSave := ret.vectorSave.trans d.vectorSave
    caller := ?_ }
  rw [← d.memory]
  exact ret.caller

theorem Delivered.replied (d : Delivered x y) {r : Wasm.HostResult α}
    (reply : Execution.replied m im X s h y r z) :
    Execution.replied m im X s h x r z := by
  cases r with
  | Return => exact d.retain reply
  | Trap => exact d.retain reply
  | Throw => exact reply

theorem Start.deliver (start : Start m im X s h i st args x)
    (present : i < m.imports.length) (resolved : h.env.funcs[i]? = some f)
    (bound : i < 2^32) (memory : y.v = x.v) (fp : y.f = x.f)
    (df : y.a.flags.df = x.a.flags.df) (target : y.a.rip = s.instancePtr.dispatch)
    (regs : y.a.gpr = (x.a.gpr.set .rdx (Bits.ofNat 64 i)).set .rax s.instancePtr.dispatch) :
    DispatchAt m im X s h ⟨i, st, args⟩ y f ∧ Delivered x y := by
  obtain ⟨ready, mode, world, admits, privateBytes⟩ := start
  have init : Prepared m im i X s args st y.a y.v := by
    rw [memory]
    exact { ready with
      rsp := by simp [regs, Table.get_set, ready.rsp]
      df := df.trans ready.df
      inst := by simp [regs, Table.get_set, ready.inst]
      arg := by simp [regs, Table.get_set, ready.arg] }
  refine ⟨⟨⟨init, by rw [fp]; exact mode, by rw [memory]; exact world, admits, privateBytes⟩,
    target, ?_, present, resolved⟩, memory, ?_, ?_, ?_⟩
  · simp [regs, Table.get_set, Bits.ofNat]
    omega
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [regs, Table.get_set]
  · simp [regs, Table.get_set]
  · simp [regs, Table.get_set]

theorem importTarget (built : Native.compile m = .ok im)
    (start : Start m im X s h i st args x)
    (rip : ∃ off, im.entries[i]? = some off ∧ x.a.rip = pc s.code off)
    (present : i < m.imports.length) (resolved : h.env.funcs[i]? = some f) :
    Reaches X (fun b v =>
      DispatchAt m im X s h ⟨i, st, args⟩ ⟨b, v, x.f⟩ f ∧ Delivered x ⟨b, v, x.f⟩) 5 x.a x.v := by
  have ok := Native.compile_imports built i present
  obtain ⟨entry, handles⟩ := Native.Image.import_dispatch ok
  simp only [Native.Image.importOK, Bool.and_eq_true, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left] at ok
  obtain ⟨bound, len, _⟩ := encoded ok.2
  simp only [List.length_map, List.length_take, List.length_drop, Array.length_toList] at len
  change min 22 (im.code.size - 22 * i) = 22 at len
  obtain ⟨off, atOff, atPC⟩ := rip
  have := Option.some.inj (atOff.symm.trans entry)
  subst off
  have call := start.1
  have low : s.code + im.code.size < 2^47 := call.placed.low _ List.mem_cons_self
  have before : s.code + (22*i) + 22 < 2^47 := by omega
  obtain ⟨nonnull, valid, _⟩ := call.placed.dispatchOK (by intro e; simp [e] at present)
  have run := handles X x.v x.a (s.code+22*i) s.instancePtr.dispatch 0
    (by simpa [pc] using atPC) before (call.code.slice _ _)
    (by rw [call.inst]; exact Nat.le_of_lt call.placed.instance_low)
    (by rw [call.inst]; exact call.placed.instance_align)
    (by rw [call.inst]; exact call.data.callback _ (.inl rfl)) valid (fun eq => (nonnull eq).elim)
  rw [ite_eq_right nonnull] at run
  refine run.mono ?_
  intro b w done
  simp only [Dispatch.Result, ite_eq_right nonnull] at done
  exact start.deliver present resolved bound done.1 rfl done.2.1 done.2.2.1 done.2.2.2

#print axioms importTarget

end LeanExe.X86.Execution
