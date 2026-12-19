module

public import DirectX86.RuntimeCode

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo

namespace LeanExe.X86.Runtime

/-- Near return with no immediate adjustment under Rattle's ordinary
user-mode assumptions. Pop an aligned word and jump to a low address. -/
theorem nearReturn {s : WpEnv} {a : IntRegs} {x : InstrState} {sp target : U64}
    {Q : IntRegs → Contents → Prop} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat target.toBytes)
    (valid : target.toNat < 2 ^ 47)
    (k : Q { a.set .rsp (sp + 8#64) with rip := target } x.mem) :
    s.Computes ret a x Q := by
  rintro r o rfl
  have shadow : r.shadowActive = false := by
    simp [Regs.shadowActive, Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  subst sp
  refine .bind (.done rfl ?_)
  refine .bind (.bind (.done rfl ?_))
  rw [shadow]
  refine .bind (.done (stackOffset o) (.bind ?_))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  refine .bind (.done (moveStack o) ?_)
  let up := r.gpr.set .rsp (r.gpr.get .rsp + 8#64)
  have lifted : Ordinary s.config {r with gpr := up} :=
    ⟨⟨o.user.code, o.user.noStep, o.user.noAlignment, o.user.keys, o.user.data, o.user.base⟩,
      o.system, o.hidden⟩
  have jumped : Ordinary s.config {r with gpr := up, rip := target} :=
    ⟨⟨o.user.code, o.user.noStep, o.user.noAlignment, o.user.keys, o.user.data, o.user.base⟩,
      o.system, o.hidden⟩
  refine .done rfl (.bind (.jump lifted valid ?_))
  refine .done (moveStack jumped) ⟨rfl, _, ?_, k⟩
  have stay : up.set .rsp (up.get .rsp + 0#64) = up := by
    apply Table.ext
    intro i
    by_cases e : i = .rsp <;> simp [e, Table.get_set]
  exact congrArg (fun g => { r with gpr := g, rip := target }) stay

#print axioms nearReturn

end LeanExe.X86.Runtime
