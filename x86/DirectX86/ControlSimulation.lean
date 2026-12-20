module

public import DirectX86.ControlImplements

/-! One simulation statement from compiler output or linked files, and
a continuation rule that hides the compiler's choice of lowering. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Object
open LeanExe.X86.Link

theorem compileChecked_implements {src obj : ByteArray}
    (ok : compileChecked src = .ok obj) :
    compileObject src = .ok obj ∧
    ∃ m im info, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧ compile m = .ok im ∧
      describe m im = .ok info ∧ obj = elf im.code info ∧
      let text := (obj.data.toList.drop 64).take im.code.size
      text = im.code.data.toList ∧
      ∀ e : Disk, ∀ code, e.bytes code im.code.size = text →
        ∀ i fn, m.funcs[i]? = some fn →
          Implements m im e code i fn (storage m im i fn) (convention m im i fn) := by
  obtain ⟨ordinary, m, im, info, decoded, imports, image, desc, file, bytes, all⟩ :=
    compileChecked_correct ok
  exact ⟨ordinary, m, im, info, decoded, imports, image, desc, file, bytes,
    fun e pos installed i fn lookup => implements_of_contract (all e pos installed i fn lookup)⟩

#print axioms compileChecked_implements

end LeanExe.X86.Native.Object

namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

theorem Artifacts.checked_implements {src : ByteArray} {m : Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (ok : Object.compileChecked src = .ok o.contents) :
    m.imports = [] ∧ ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      ∀ i fn, m.funcs[i]? = some fn →
        let im := Native.Image.mk o.text entries
        Implements m im e code i fn (storage m im i fn) (convention m im i fn) := by
  obtain ⟨imports, entries, code, table, loc, all⟩ := files.checked_executions fits ok
  exact ⟨imports, entries, code, table, loc, fun i fn lookup =>
    implements_of_contract (all i fn lookup)⟩

theorem Implements.then_run {m : Module} {im : Native.Image} {e : Disk}
    {pos i off fuel : Nat} {fn : Function} {plan : Storage}
    {α : Type} {st : Store α} {host : HostEnv α} {args : Words} {y : UInt64}
    {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
    {sp bp low p q balance : U64} {caller scratch : Words} {Q : IntRegs → MachineView → Prop}
    (proof : Implements m im e pos i fn plan)
    (entry : im.entries[m.imports.length+i]? = some off)
    (source : run fuel m (m.imports.length+i) st (arguments fn.numParams args).reverse host =
      .Success [.i64 y] st)
    (layout : MappedCall e (pos+off) (im.entries[m.imports.length+i+1]?.getD im.code.size-off)
      (readWord im.code (off+34)) (readWord im.code (off+34)/8) X a v (base+off) count sp bp p q
      balance caller args scratch)
    (space : plan.ready m im e pos i fn off fuel X v base count sp bp low p q balance)
    (below : base+im.entries[m.imports.length+i+1]?.getD im.code.size ≤ low.toNat)
    (depth : low.toNat ≤ bp.toNat)
    (apart : q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config)
    (paid : readWord im.code (off+1) ≤ balance.toNat)
    (room : fn.numParams ≤ count) (nonempty : 0 < count)
    (next : ∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y b w →
      Path X Q b w) :
    Path X Q a v := by
  obtain ⟨start, here, _, execute⟩ := proof
  have same := Option.some.inj (here.symm.trans entry)
  subst start
  exact (execute (args := args) source layout space below depth apart policy paid room nonempty).bind next

theorem Implements.then_typed {m : Module} {im : Native.Image} {e : Disk}
    {pos i off fuel : Nat} {fn : Function} {plan : Storage}
    {α : Type} {st : Store α} {host : HostEnv α} {args : Words} {y : Value}
    {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
    {sp bp low p q balance : U64} {caller scratch : Words} {Q : IntRegs → MachineView → Prop}
    (proof : Implements m im e pos i fn plan .typed)
    (entry : im.entries[m.imports.length+i]? = some off)
    (source : run fuel m (m.imports.length+i) st (Typed.params fn.params args).reverse host =
      .Success [y] st)
    (layout : MappedCall e (pos+off) (im.entries[m.imports.length+i+1]?.getD im.code.size-off)
      (readWord im.code (off+34)) (readWord im.code (off+34)/8) X a v (base+off) count sp bp p q
      balance caller args scratch)
    (space : plan.ready m im e pos i fn off fuel X v base count sp bp low p q balance)
    (below : base+im.entries[m.imports.length+i+1]?.getD im.code.size ≤ low.toNat)
    (depth : low.toNat ≤ bp.toNat)
    (apart : q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config)
    (paid : readWord im.code (off+1) ≤ balance.toNat)
    (room : fn.numParams ≤ count) (nonempty : 0 < count)
    (next : ∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count args (Typed.bits y) b w →
      Path X Q b w) :
    Path X Q a v := by
  obtain ⟨start, here, _, execute⟩ := proof
  have same := Option.some.inj (here.symm.trans entry)
  subst start
  exact (execute (args := args) (y := Typed.bits y) ⟨y, rfl, source⟩ layout space below depth apart policy paid room nonempty).bind next

theorem Implements.then_scalar {m : Module} {im : Native.Image} {e : Disk}
    {pos i off fuel : Nat} {fn : Function}
    {α : Type} {st : Store α} {host : HostEnv α} {args : Words} {y : Value}
    {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
    {sp bp p q balance : U64} {caller scratch : Words} {Q : IntRegs → MachineView → Prop}
    (proof : Implements m im e pos i fn .scalar .typed)
    (entry : im.entries[m.imports.length+i]? = some off)
    (source : run fuel m (m.imports.length+i) st (Typed.params fn.params args).reverse host =
      .Success [y] st)
    (layout : MappedCall e (pos+off) (im.entries[m.imports.length+i+1]?.getD im.code.size-off)
      (readWord im.code (off+34)) (readWord im.code (off+34)/8) X a v (base+off) count sp bp p q
      balance caller args scratch)
    (below : base+im.entries[m.imports.length+i+1]?.getD im.code.size ≤ bp.toNat)
    (apart : q.toNat + 8*count ≤ bp.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config)
    (paid : readWord im.code (off+1) ≤ balance.toNat)
    (room : fn.numParams ≤ count) (nonempty : 0 < count)
    (next : ∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance bp sp count args (Typed.bits y) b w →
      Path X Q b w) :
    Path X Q a v := by
  obtain ⟨start, here, _, execute⟩ := proof
  have same := Option.some.inj (here.symm.trans entry)
  subst start
  exact (execute (args := args) (st := st) (host := host) (fuel := fuel)
    ⟨y, rfl, source⟩ layout rfl below (Nat.le_refl _) apart policy paid room nonempty).bind next

#print axioms Implements.then_typed
#print axioms Implements.then_scalar
#print axioms Artifacts.checked_implements
#print axioms Implements.then_run

end LeanExe.X86.Link
