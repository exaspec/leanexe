module

public import DirectX86.RuntimeCorrect
public import DirectX86.SelectBody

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

/-- A return address at the top of the stack can point to any verified
continuation in the same file, including one located before the callee. -/
theorem returnTo {X : Setting} {g : Registers} {stack : List U64} {out : Traces}
    {rest target : Code} (rsp : g.get .rsp = pointer (X.address target :: stack))
    (there : X.EndsWith target)
    (k : Ends X target (g.set .rsp (pointer stack)) stack out) :
    Ends X (ret :: rest) g (X.address target :: stack) out := by
  intro here _ v m
  have ⟨aligned, low, up⟩ := pointer_cons (w := X.address target) m.room
  have valid : (X.address target).toNat < 2 ^ 47 := by
    have := X.small
    simp [Setting.address, base]
    omega
  refine m.compute here fun _ _ _ plain restarts =>
    nearReturn plain restarts aligned low rsp m.top valid ?_
  rw [← up]
  exact k there _ _ m.pop

/-- The argument registers and the caller's return address determine the
entry state. The continuation receives RAX and its own stack back. -/
def Returns {n : Nat} (code : Code) (args : Fin n → UInt64) (y : UInt64) : Prop :=
  ∀ {X : Setting} {rest target : Code} {g : Registers} {stack : List U64} {out : Traces},
    (∀ i, g.get (reg i) = (args i).toBitVec) →
    g.get .rsp = pointer (X.address target :: stack) →
    stack.length + 1 + (assemble code).length ≤ X.file.length →
    X.EndsWith target →
    (∀ cur, Kept g cur → cur.get .rsp = pointer stack →
      cur.get .rax = y.toBitVec → Ends X target cur stack out) →
    Ends X (code ++ ret :: rest) g (X.address target :: stack) out

theorem returns_of_computes {n : Nat} {code : Code} {args : Fin n → UInt64} {y : UInt64}
    (body : Computes code args y) : Returns code args y := by
  intro X rest target g stack out inputs rsp room there k
  refine body inputs rsp room fun cur kept sp result => returnTo sp there ?_
  exact k _ kept.rsp (by simp [Table.get_set]) (by simpa [Table.get_set] using result)

#print axioms returnTo
#print axioms returns_of_computes

end LeanExe.X86.Runtime

namespace LeanExe.X86.Native

open LeanExe.X86.Runtime Wasm

/-- For any function assigned a register body, the bytes used by the
module compiler implement the same body as the raw callable function.
The simulation yields a result before any assumptions on host or store. -/
theorem selected_correct {m : Module} {index n : Nat} {t : Tree n}
    (h : selected m index n = some t) :
    n ≤ 3 ∧ functionBytes t = (bodyBytes t).map UInt8.toBitVec ++ [0xc3] ∧
    ∃ extra : Nat, ∀ args : Fin n → UInt64, ∃ y : UInt64,
      Runtime.Computes t.code args y ∧ Returns t.code args y ∧
      ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
        Wasm.run (fuel + extra + 1) m index st (params args).reverse env = .Success [.i64 y] st := by
  unfold selected at h
  split at h <;> try contradiction
  obtain ⟨bound, extra, run⟩ := lowerFunction_run h
  refine ⟨bound, ?_, extra, fun args =>
    ⟨_, computes t args, returns_of_computes (computes t args), fun fuel st env => run args fuel st env⟩⟩
  simp [functionBytes_eq, bodyBytes, List.map_map, Function.comp_def]

#print axioms selected_correct

end LeanExe.X86.Native
