module

public import DirectX86.ReentryStart
public import DirectX86.SubsiteReturn

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

namespace Reentry

variable (r : Reentry s)

theorem resume {status : UInt32} {z : Machine}
    (start : Start m im X s h idx st args x) (ok : h.admits t.host)
    (setup : Kept m X r.site h x.v y.v)
    (back : Returned m im X r.site h y t status vs z) :
    Start m im X s h idx t args {x with v := z.v} ∧ Kept m X s h x.v z.v := by
  have pl := start.1.placed
  have sub := r.sub pl
  have keep : Kept m X r.site h x.v z.v := setup.trans back.caller
  have clean := start.2.2.2.2
  have := r.aligned
  have := r.room
  have := r.below
  have top : r.site.stackTop % 8 = 0 := by change r.top % 8 = 0; omega
  have vec : r.site.vector.toNat % 8 = 0 := by rw [r.vector pl]; omega
  refine ⟨⟨⟨pl, back.apart, start.1.policy, start.1.cpu, back.installed, start.1.rsp, start.1.df,
    start.1.inst, start.1.arg, ?_, fun _ hi => sub.frame (z := z) pl clean top vec start.1.frame keep back hi,
    start.1.fits, ?_, ?_, back.memory⟩, start.2.1, back.world, ok, clean⟩, sub.kept keep⟩
  · refine sub.parent pl clean keep (.inl ?_) ?_ ?_ start.1.saved
    · simp only [Region.inside, Site.stack]
      omega
    · simp only [Region.apart, Site.stack, site]
      omega
    · simp only [Region.apart, Site.args, r.vector pl]
      change _ ∨ _ ∨ _ ∨ r.top + 8*r.count ≤ _
      omega
  · refine ⟨start.1.params.1, ?_⟩
    intro j val atV
    obtain ⟨ty, _, types, space⟩ := start.1.fits
    have lt := (List.getElem?_eq_some_iff.mp atV).1
    have range : j < s.count := by rw [types.length] at lt; omega
    obtain ⟨u, repr, read⟩ := start.1.params.2 _ _ atV
    obtain ⟨w, held⟩ := start.1.writable j range
    cases read_word held read
    exact ⟨_, repr, sub.argument pl clean keep range held _ (.inl rfl)⟩
  · intro j lt
    obtain ⟨u, held⟩ := start.1.writable j lt
    exact ⟨u, sub.argument pl clean keep lt held⟩

theorem respond {status result : UInt32} {z : Machine} {output : List Wasm.Value}
    (start : Start m im X s h idx st args x) (stable : h.stable X) (ok : h.admits t.host)
    (setup : Kept m X r.site h x.v y.v)
    (back : Returned m im X r.site h y t status vs z)
    (types : typed output ts) (space : output.length ≤ s.count) :
    Returned m im X s h x t result output (replyWith s {x with v := z.v} result output) := by
  obtain ⟨ready, keep⟩ := r.resume start ok setup back
  have reply := ready.replyWith stable result types space
  exact { reply with caller := keep.trans reply.caller }

end Reentry

#print axioms Reentry.respond

end LeanExe.X86.Execution
