module

public import DirectX86.CallSetup

/-! Compose a checked setup sequence, the return-address push, and
the linked import stub up to entry to the host callback. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch Wasm

/-- Both the setup and the import stub are addressed relative to the same
mapped text base. The stack word just below RSP may contain any value. -/
def SiteTransfers (m : Wasm.Module) (i atByte slot : Nat) (bytes stub : List Byte) : Prop :=
  ∀ {α} (env : HostEnv α) (st : Wasm.Store α) (decl : ImportDecl) (host : HostFn α)
    (args rest : List Value) (X : Setting) (v : MachineView) (a : IntRegs) (base : Nat)
    (fn sp : U64) (caller : Words),
    m.imports[i]? = some decl → env.funcs[i]? = some host → args.length = decl.params.length →
    VectorAt X v (addr (a.gpr.get .rsp) slot) args →
    a.rip = pc (base+atByte) 0 → base+atByte+16 < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .execute (base+atByte) bytes →
    a.gpr.get .rsp = sp + 24 → sp.toNat + 24 + 8*slot < 2^47 →
    Cells X (base+22*i) stub sp 3 caller v →
    (a.gpr.get .r12).toNat + 48 ≤ 2^47 → (a.gpr.get .r12).toNat % 8 = 0 →
    ((a.gpr.get .r12).toNat + 48 ≤ sp.toNat ∨ sp.toNat + 24 ≤ (a.gpr.get .r12).toNat + 40) →
    PointsTo v.kernel.space X.footprint v.mem .read ((a.gpr.get .r12).toNat + 40) fn.toBytes →
    fn.toNat < 2^47 → fn ≠ 0 →
    Reaches X (fun b w =>
      let idx := (b.gpr.get .rdx).toNat
      Outside X sp 3 v w ∧
      Cells X (base+22*i) stub sp 3 (returnSlot caller (base+atByte+11)) w ∧
      b.rip = fn ∧ b.gpr.get .rdi = a.gpr.get .r12 ∧ b.gpr.get .rsp = sp+16 ∧
      b.gpr.get .rsi = addr (a.gpr.get .rsp) slot ∧ VectorAt X w (b.gpr.get .rsi) args ∧
      idx = i ∧ m.imports[idx]? = some decl ∧ env.funcs[idx]? = some host ∧
      ∀ fuel, Wasm.run fuel m i st (args.reverse ++ rest) env =
        resume decl rest (host.invoke st args)) 8 a v

theorem siteTransfers {m : Wasm.Module} {i atByte slot : Nat} {bytes stub : List Byte}
    (ok : checkSite bytes atByte (22*i) slot = true) (size : stub.length = 22)
    (transfer : Transfers m i stub) : SiteTransfers m i atByte slot bytes stub := by
  intro α env st decl host args rest X v a base fn sp caller imp resolved arity vec rip low
    held rsp room slots fits aligned disjoint pointer valid nonnull
  refine (setup ok rip low held).bind (k := 6) ?_
  rintro b _ ⟨rfl, regs, call⟩
  have stack : b.gpr.get .rsp = sp + 24 := by simp [regs, Table.get_set, rsp]
  refine (call.enter stack slots).bind (k := 5) ?_
  rintro c u ⟨entry, pushed, _, saved, out⟩
  have inst : c.gpr.get .rdi = a.gpr.get .r12 := by simp [pushed, regs, Table.get_set]
  have ptr : c.gpr.get .rsi = addr (a.gpr.get .rsp) slot := by simp [pushed, regs, Table.get_set]
  have after : VectorAt X u (c.gpr.get .rsi) args := by
    rw [ptr]
    refine ⟨vec.1, fun j arg get => ?_⟩
    obtain ⟨word, rep, data⟩ := vec.2 j arg get
    refine ⟨word, rep, out.keep data (.inr ?_)⟩
    rw [rsp]
    change BitVec.toNat sp + 24 + 8*slot < 2^47 at room
    change BitVec.toNat sp + 8*3 ≤ BitVec.toNat (addr (sp + 24) slot) + 8*j
    simp [addr, disp, Bits.ofNat, BitVec.toNat_add]
    omega
  have below := slots.low
  rw [size] at below
  refine (transfer env st decl host args rest X u c (base+22*i) fn imp resolved arity after
    entry below saved.text (inst ▸ fits) (inst ▸ aligned) ?_ valid nonnull).mono ?_
  · rw [inst]
    exact out.keep pointer disjoint
  rintro d w ⟨rfl, toHost, rdi, top, rsi, vector, index, used, found, source⟩
  rw [pushed, Table.get_set_self] at top
  exact ⟨out, saved, toHost, rdi.trans inst, top, rsi.trans ptr, vector, index, used, found, source⟩

#print axioms siteTransfers

end LeanExe.X86.Link
