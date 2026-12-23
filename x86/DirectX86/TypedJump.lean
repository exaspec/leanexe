module

public import DirectX86.TypedMove

/-! Unconditional jumps leave the rest of the source sequence unreachable. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem jumpPath {mv : Move}
    (ok : transferOK (Copy.window arity body ps.length) n off pc mv = true) :
    SegmentRun m im e pos entry arity ps.length n body pc off p ws (mv.apply ws) lim := by
  intro X a b x w base bp low ptr balance start text ct _ _ active
  exact active.chunk ct (fun h => transfer h ok)

def Passage.leave {j : Nat} {l : Mark} (found : ls[j]? = some l)
    (plan : Relocate ps ts l) :
    Passage m im entry arity n body ps t stop ls floor off ts (.br j :: q) :=
  ⟨off+plan.move.width+5, none, [], fun pcs =>
    transferOK (Copy.window arity body ps.length) n off (pcs[j]?.getD 0) plan.move,
    Flat.exit (p := []) (d := j) Flat.empty (.inr rfl), by
    intro pcs ok _ e pos lim _ ws vs fit α fuel st host _ ends
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      refine ⟨plan.move.apply ws, _, .Break j st (state ps (plan.move.apply ws) vs), ?_,
        .jump (.br found rfl (plan.stack fit)), jumpPath ok⟩
      rw [exec, execOne.eq_def]
      simp only [state, plan.params]⟩

theorem Relocate.result (plan : Relocate ps ts ⟨[],[t]⟩)
    (fit : Fits ws ps.length ts vs) :
    ∃ v xs, vs = v :: xs ∧ Encodes t (plan.move.apply ws ps.length) v := by
  have h := plan.stack fit
  cases vs with
  | nil => simp only [List.take_nil, List.drop_nil, List.nil_append] at h; cases h
  | cons v xs =>
    refine ⟨v, xs, rfl, ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons,
      List.take_zero, Nat.sub_zero, List.drop_succ_cons, List.drop_length, List.append_nil] at h
    cases h with
    | cons top => exact top

def Passage.ret (plan : Relocate ps ts ⟨[],[t]⟩) :
    Passage m im entry arity n body ps t stop ls floor off ts (.ret :: q) :=
  ⟨off+plan.move.width+5, none, [], fun _ =>
    transferOK (Copy.window arity body ps.length) n off stop plan.move,
    Flat.exit (p := []) (d := 0) Flat.empty (.inl rfl), by
    intro pcs ok _ e pos lim _ ws vs fit α fuel st host _ ends
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      obtain ⟨v, xs, rfl, top⟩ := plan.result fit
      refine ⟨plan.move.apply ws, stop, .Return st (v :: xs), ?_, .jump (.ret rfl top), jumpPath ok⟩
      rw [exec, execOne.eq_def]
      rfl⟩

#print axioms Passage.leave
#print axioms Passage.ret

end LeanExe.X86.Native.Typed
