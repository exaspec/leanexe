module

public import DirectX86.InWord

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv
namespace LeanExe.X86.Memory

def addr (base : Option Gpr) (d : U64) : Address :=
  ⟨.ds, match base with | some g => .regs (some g) none | none => .rip, d, .b64⟩

def atBase (a : IntRegs) (base : Option Gpr) : U64 :=
  match base with | some g => a.gpr.get g | none => a.rip

variable {s : WpEnv} {x : InstrState} {a : IntRegs} {Q : IntRegs → Contents → Prop}
  {p d : U64} {base : Option Gpr} {dst : Gpr}

theorem effective {env : Sem.Env} {r : Regs}
    (eq : atBase (intRegs r.user) base + d = p) :
    effectiveAddress (addr base d) env r = .ret (p, r) := by
  refine bind_done rfl ?_
  cases base with
  | none => exact congrArg (fun v => Prog.ret (v, r)) eq
  | some g =>
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get g + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) eq

variable (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (eq : atBase a base + d = p)
include plain restarts eq

theorem read64 {v : U64} (low : p.toNat + 8 ≤ 2^47) (within : p.toNat % 8 = 0)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (k : Q (a.set dst v) x.mem) :
    s.Computes (.move (.mov .b64 (.reg (.low dst) (.mem (addr base d))))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r) (effective eq) ?_)))))
  exact load plain restarts rfl (by decide) (by omega) low o held ⟨rfl, _, rfl, k⟩

theorem read32 {v : Bits 32} (low : p.toNat + 4 ≤ 2^47) (within : p.toNat % 8 + 4 ≤ 8)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (k : Q (a.set dst (v.setWidth 64)) x.mem) :
    s.Computes (.move (.mov .b32 (.reg (.low dst) (.mem (addr base d))))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r) (effective eq) ?_)))))
  exact load plain restarts rfl (by decide) within low o held ⟨rfl, _, rfl, k⟩

theorem compare32 {v imm : Bits 32} (low : p.toNat + 4 ≤ 2^47) (within : p.toNat % 8 + 4 ≤ 8)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (k : Q { a with flags := compareFlags v imm a.flags } x.mem) :
    s.Computes (.arithmetic (.cmp .b32 (.mem (addr base d) (.imm imm)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r) (effective eq) ?_)))))
  exact load plain restarts rfl (by decide) within low o held ⟨rfl, _, rfl, k⟩

variable {old : List Byte} {src : Gpr}

theorem write32 (low : p.toNat + 4 ≤ 2^47) (within : p.toNat % 8 + 4 ≤ 8)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (length : old.length = 4)
    (k : Q a (s.space.store x.mem p.toNat (Bits.toBytes ((a.gpr.get src).setWidth 32)))) :
    s.Computes (.move (.mov .b32 (.mem (addr base d) (.reg (.low src))))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (r' := r) (effective eq) ?_))))))
  exact store plain restarts rfl (by decide) within low o held length ⟨rfl, _, rfl, k⟩

theorem write16Imm {v : Bits 16} (low : p.toNat + 2 ≤ 2^47) (within : p.toNat % 8 + 2 ≤ 8)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (length : old.length = 2)
    (k : Q a (s.space.store x.mem p.toNat v.toBytes)) :
    s.Computes (.move (.mov .b16 (.mem (addr base d) (.imm v)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (r' := r) (effective eq) ?_))))))
  exact store plain restarts rfl (by decide) within low o held length ⟨rfl, _, rfl, k⟩

#print axioms read64
#print axioms read32
#print axioms compare32
#print axioms write32
#print axioms write16Imm

end LeanExe.X86.Memory
