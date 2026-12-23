module

public import DirectX86.StateReplay
public import DirectX86.ReentryCall

@[expose] public section

namespace LeanExe.X86.StateModule
open Wasm Wasm.SmallStep Execution

open _root_.X86 _root_.X86.Demo Dispatch

def maxWord : UInt64 := 0xffffffffffffffff

variable {im : Native.Image} {X : Setting} {outer : Site} {x : Machine}
    {post : Machine → Prop} {st : Store Unit} {off pad : Nat} {back : _root_.X86.User.U64}

def reentrant (im : Native.Image) (X : Setting) (outer : Site) (off pad : Nat) (back : _root_.X86.User.U64)
    (q : Request Unit) (x : Machine) (post : Machine → Prop) :=
  ∃ (s : Site) (r : Reentry s), s.code = outer.code ∧ s.instancePtr = outer.instancePtr ∧
    s.stackLow = outer.stackLow ∧ s.stackTop ≤ outer.stackTop ∧
    DispatchAt sample im X s host q x twice ∧ q.args = [.i64 maxWord] ∧
    r.top + 32 + 16*pad = s.stackTop ∧ r.count = 2 ∧ r.back = back ∧
    let y := r.enter x off []
    Runs X (callbackAt sample im X r.site host 48)
      (fun z => Returned sample im X r.site host y q.store 0 [.i32 0x3f800000, .i32 2] z ∧
        post (replyWith s {x with v := z.v} 0 [.i64 (maxWord*2)])) [request q.store 0] y

theorem dispatch (all : Implements sample im) (entry : im.entries[17]? = some off)
    (charge17 : charge sample im 17 = 48)
    (enough : 96 ≤ outer.budget.toNat) (room : 128 + 16*pad ≤ outer.stackBytes)
    (ret : back.toNat < 2^47)
    (call : callbackAt sample im X outer host 48 (request st maxWord) x post) :
    reentrant im X outer off pad back (request st maxWord) x post := by
  obtain ⟨s, f, ⟨code, shared, low, top, ⟨d, limit, debit, slack⟩⟩, atHost, _, next⟩ := call
  have same : some twice = some f := atHost.function
  cases same
  have align := atHost.ready.1.placed.call
  have space : s.stackLow + 136 + 16*pad ≤ s.stackTop + d := by
    unfold Site.stackBytes at room slack
    omega
  let r : Reentry s := ⟨s.stackTop - (32+16*pad), 2, back, by omega, by omega, by omega, ret⟩
  have peak17 : peak sample im [allocate sample im 17] [] ≤ 48 := by
    simp [peak, allocate, charge17]
  obtain ⟨setup, run⟩ := r.call (ty := ⟨[], [.i32, .i32]⟩) atHost.ready all stateless.resolved
    stable (stateless.responsive stable) entry rfl (vs := []) trivial (Nat.le_refl _)
    (replayCall.sound (after_host st) peak17) (by omega)
    (by simp only [Site.stackBytes, Reentry.site, r]; omega)
  refine ⟨s, r, code, shared, low, top, atHost, rfl, ?_, rfl, rfl, ?_⟩
  · simp only [r]
    omega
  refine run.mono ?_
  intro z returned
  have result : Returned sample im X r.site host (r.enter x off []) st 0
      [.i32 0x3f800000, .i32 2] z := returned
  have fits := atHost.ready.1.fits
  obtain ⟨ty, sig, _, count⟩ := fits
  change some (FuncType.mk [.i64] [.i64]) = some ty at sig
  cases sig
  exact ⟨result, next _ (r.respond (result := 0) (ts := [.i64]) (output := [.i64 (maxWord*2)])
    atHost.ready stable trivial setup result ⟨trivial, trivial⟩ count)⟩

#print axioms dispatch

end LeanExe.X86.StateModule
