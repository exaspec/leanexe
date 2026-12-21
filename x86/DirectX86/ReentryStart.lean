module

public import DirectX86.ReentrySite
public import DirectX86.HostReply

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

namespace Reentry

variable (r : Reentry s)

def enter (x : Machine) (off : Nat) (args : List Wasm.Value) : Machine :=
  let a := ((x.a.set .rsp (Bits.ofNat 64 (r.top-8))).set .rdi s.instancePtr.base).set .rsi r.site.vector
  ⟨{a with rip := pc s.code off}, storeValues (r.push x.v) r.site.vector args,
    {x.f with mxcsr := Mxcsr.initial}⟩

theorem beginCall {j : Nat} {ty : Wasm.FuncType} (start : Start m im X s h idx st args x)
    (stable : h.stable X) (sig : signature m j = some ty) (types : typed vs ty.params)
    (space : max ty.params.length ty.results.length ≤ r.count) :
    Start m im X r.site h j st vs (r.enter x off vs) ∧
    Kept m X r.site h x.v (r.enter x off vs).v := by
  have pl := start.1.placed
  have p := r.placed pl
  have sub := r.sub pl
  have low : r.site.vector.toNat + 8*r.count < 2^47 := p.low r.site.args (by simp [Site.regions])
  obtain ⟨push, saved, frame, buffer⟩ := r.pushed start
  obtain ⟨store, values, writable⟩ := buffer.store (ptr := r.site.vector) start.1.apart low
    types (types.length.le.trans ((Nat.le_max_left ..).trans space))
  have update : Writes X (fun i => r.site.stack.contains i ∨ r.site.args.contains i) x.v (r.enter x off vs).v :=
    (push.weaken fun _ h => Or.inl h).trans (store.weaken fun _ h => Or.inr h)
  have own := update.weaken (Q := r.site.owned m) (by
    rintro _ (hit | hit)
    · exact ⟨_, List.mem_cons_self, hit⟩
    · exact ⟨_, .tail _ List.mem_cons_self, hit⟩)
  have clean := sub.clean start.2.2.2.2
  have keep : clear r.site.args.contains r.site.stack :=
    fun _ hit => (p.stack (r := r.site.args) (by simp)).exclude hit
  have data : Data m X r.site.instancePtr st x.v r.site.budget := start.1.data
  have installed : Installed X x.v r.site im := start.1.code
  have := r.room
  have := r.below
  have := pl.top
  refine ⟨⟨⟨p, start.1.apart, start.1.policy, start.1.cpu, own.installed p installed,
    ?_, start.1.df, rfl, rfl, store.word saved ?_, ?_, ⟨_, sig, types, space⟩,
    values, writable, data.stable p update (fun _ hit => hit)⟩,
    rfl, own.preserves stable clean start.2.2.1, start.2.2.2.1, clean⟩, own.kept⟩
  · change (r.top-8) % 2^64 + 8 = r.top
    omega
  · intro i hit
    apply keep
    simp only [Region.contains, Site.stack, site] at hit ⊢
    omega
  · intro i bound
    obtain ⟨u, atU⟩ := frame i bound
    refine ⟨u, store.word atU ?_⟩
    intro j hit
    apply keep
    simp only [Region.contains, Site.stack, site] at hit bound ⊢
    omega

end Reentry

#print axioms Reentry.beginCall

end LeanExe.X86.Execution
