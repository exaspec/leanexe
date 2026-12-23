module

public import DirectX86.NearReturn

/-! A direct or indirect CALL stores the following instruction address in an
aligned stack word. Both orders of the early target check are allowed. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Runtime

theorem beforeFault_ok {m first : Sem Unit} {env : Sem.Env} {r : Regs}
    (h : m env r = .ret ((), r)) :
    Sem.beforeFault m first env r = .ret ((), r) := by
  have saved : (do return (← m, ← Sem.regs) : Sem (Unit × Regs)) env r =
      .ret (((), r), r) := bind_done h rfl
  unfold Sem.beforeFault Sem.onFault
  refine bind_done (a := .inr ((), r)) (r' := r) ?_ rfl
  unfold Sem.attempt
  refine bind_done (a := .ret ((), r)) (r' := r) ?_ rfl
  unfold Sem.detach
  rw [saved]
  rfl

theorem callGuard {s : WpEnv} {r : Regs} {x : InstrState} {Q : Unit → Regs → InstrState → Prop}
    {target : U64} {check : Sem Unit} (o : Ordinary s.config r)
    (low : target.toNat < 2^47) (k : Q () r x) :
    s.Runs (Sem.unlessShown .badCallPushes (Sem.beforeFault (Sem.checkTarget target) check)) r x Q := by
  have safe : Sem.checkTarget target s.env r = .ret ((), r) :=
    bind_done (o.linearCode (canonical_low low)) rfl
  refine .bind ?_
  refine ⟨trivial, fun late _ => ?_⟩
  cases late
  · exact Runs.done (beforeFault_ok safe) k
  · exact k

theorem callToLow {s : WpEnv} {r : Regs} {x : InstrState} {sp target : U64} {old : List Byte}
    {Q : Unit → Regs → InstrState → Prop} {shadowed : Bool}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (rsp : r.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (o : Ordinary s.config r) (valid : target.toNat < 2 ^ 47)
    (k : Q () {r with gpr := r.gpr.set .rsp sp, rip := target}
      {x with mem := s.space.store x.mem sp.toNat r.rip.toBytes}) :
    s.Runs (callTo .b64 target shadowed) r x Q := by
  have shadow : r.shadowActive = false := by
    simp [Regs.shadowActive, Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.bind (.done rfl ?_))
  rw [shadow, Bool.and_false]
  refine .bind (callGuard o valid ?_)
  refine .bind (.bind (.done (stackOffset o) ?_))
  refine .mono (.storeSlot plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  refine .done (moveStack o) ?_
  let up := r.gpr.set .rsp (r.gpr.get .rsp + -8#64)
  have lifted : Ordinary s.config { r with gpr := up } :=
    ⟨⟨o.user.code, o.user.noStep, o.user.noAlignment, o.user.keys, o.user.data, o.user.base⟩,
      o.system, o.hidden⟩
  refine .bind (.done (a := ()) ?_ (.jump lifted valid k))
  unfold popAtFault
  refine bind_done rfl (when_false ?_)
  change (r.shadowActive && !r.in64BitMode) = false
  rw [shadow]; rfl

theorem nearCall {s : WpEnv} {a : IntRegs} {x : InstrState} {sp offset : U64} {old : List Byte}
    {Q : IntRegs → Contents → Prop} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : (a.rip + offset).toNat < 2 ^ 47)
    (k : Q { a.set .rsp sp with rip := a.rip + offset }
      (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (.branch (.call .b64 offset)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact callToLow plain restarts aligned low rsp held size o valid ⟨rfl, _, rfl, k⟩

theorem viaRegister {s : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64} {g : Gpr} {old : List Byte}
    {Q : IntRegs → Contents → Prop} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : (a.gpr.get g).toNat < 2 ^ 47)
    (k : Q { a.set .rsp sp with rip := a.gpr.get g }
      (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (.branch (.callIndirect .tracked .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind
    (callToLow plain restarts aligned low rsp held size o valid ?_)))))
  refine .bind (.done rfl (.when (fun _ => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  refine .bind (.done rfl (.when (fun _ => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  refine .bind (.done rfl (.when (fun bad => ?_) (fun _ => ⟨rfl, _, rfl, k⟩)))
  have off : r.tracking = false := by simp [Regs.tracking, o.enforcement, CetControl.ofBits, Bits.bit]
  exact Bool.noConfusion (off.symm.trans bad)

#print axioms viaRegister
#print axioms callGuard
#print axioms nearCall

end LeanExe.X86.Runtime
