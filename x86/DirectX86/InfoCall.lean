module

public import DirectX86.InfoInstall
public import DirectX86.InfoLookup
public import DirectX86.CallEvidence

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open _root_.X86 _root_.X86.User _root_.X86.Demo Execution Dispatch

variable {α : Type} {m : Wasm.Module} {im : Image} {c : Contents} {s : Site} {X : Setting}
    {x : Machine} {h : Host α} {z : α} {args : List Wasm.Value} {idx : Nat} {f : Function}

structure Caller (m : Wasm.Module) (im : Image) (X : Setting) (s : Site)
    (h : Host α) (z : α) (args : List Wasm.Value) (x : Machine) : Prop where
  placed : Placed s m im
  fresh : Fresh m s X x.v
  policy : Budget.restartSafe X.config
  cpu : X.config.Supports processorFeatures
  code : Installed X x.v s im
  df : x.a.flags.df = false
  saved : Execution.word X x.v (s.stackTop - 8) s.returnTo
  frame : ∀ i, s.stackLow + 8*(i+1) ≤ s.stackTop → ∃ w, Execution.word X x.v (s.stackLow + 8*i) w
  params : VectorAt X x.v s.vector args
  writable : ∀ i, i < s.count → ∃ w, Execution.word X x.v (s.vector.toNat + 8*i) w
  world : h.world z x.v
  admits : h.admits z
  priv : ∀ r ∈ s.regions m im, PrivateDisjoint h r

def Contents.enter (c : Contents) (s : Site) (f : Function) (x : Machine) : Machine :=
  let a := ((x.a.set .rsp (Bits.ofNat 64 (s.stackTop-8))).set .rdi s.instancePtr.base).set .rsi s.vector
  ⟨{a with rip := pc s.code f.entry}, c.install s.instancePtr s.budget x.v,
    {x.f with mxcsr := Mxcsr.initial}⟩

theorem clear_arg (placed : Placed s m im) {i : Nat} (lt : i < s.count) :
    clear (touched m s) ⟨s.vector.toNat+8*i, 8⟩ := by
  rintro j inside ⟨r, hr, hit⟩
  apply (placed.args hr).exclude _ hit
  simp only [Region.contains, Site.args] at inside ⊢
  omega

theorem Describes.start (desc : Describes m im c) (v : Wasm.Encoding.Spec.Validity.Module m)
    (fits : c.Fits) (ident : Identifies m im idx f)
    (ok : ∃ t, Execution.signature m idx = some t ∧ typed args t.params)
    (space : max f.params.length f.results.length ≤ s.count)
    (stable : h.stable X) (call : Caller m im X s h z args x) :
    Start m im X s h idx (initial m z) args (c.enter s f x) := by
  obtain ⟨_, ps, rs, sig, pt, rt⟩ := ident
  obtain ⟨t, et, arg⟩ := ok
  have actual := (Native.Interval.signature_of_native sig).1
  cases Option.some.inj (et.symm.trans actual)
  rw [← pt.length_eq, ← rt.length_eq] at space
  obtain ⟨change, laid⟩ := desc.install fits call.placed call.fresh
  have held := desc.data v fits z laid
  have post := change.world call.world stable (by
    rintro i ⟨r, mem, lo, hi⟩
    exact call.priv r (by simp [Site.regions, mem]) _ lo hi)
  have room := call.placed.room
  have low := call.placed.top
  refine ⟨⟨call.placed, ?_, call.policy, call.cpu, (change.weaken (fun _ => touched.owned)).installed
    call.placed call.code, ?_, call.df, rfl, rfl, change.word call.saved ?_, ?_,
    ⟨_, actual, arg, space⟩, ?_, ?_, held⟩, rfl, post, call.admits, call.priv⟩
  · change (c.install s.instancePtr s.budget x.v).kernel.space.Apart
    rw [change.kernel]
    exact call.fresh.apart
  · change (Bits.ofNat 64 (s.stackTop-8)).toNat + 8 = s.stackTop
    change (s.stackTop-8) % 2^64 + 8 = s.stackTop
    omega
  · intro i inside
    apply clear_stack call.placed i
    simp only [Region.contains, Site.stack] at inside ⊢
    omega
  · intro i lt
    obtain ⟨w, atW⟩ := call.frame i lt
    refine ⟨w, change.word atW ?_⟩
    intro j inside
    apply clear_stack call.placed j
    simp only [Region.contains, Site.stack] at inside ⊢
    omega
  · refine ⟨call.params.1, ?_⟩
    intro i value hit
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [typed.length arg] at lt
    obtain ⟨w, rep, atW⟩ := call.params.2 _ _ hit
    have within : i < s.count := Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_max_left ..) space)
    exact ⟨w, rep, change.keep atW (clear_arg call.placed within)⟩
  · intro i lt
    obtain ⟨w, held⟩ := call.writable i lt
    exact ⟨w, change.word held (clear_arg call.placed lt)⟩

#print axioms Describes.start

end LeanExe.X86.Native.Object.Info
