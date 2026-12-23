module

public import DirectX86.ScalarCertificate

/-! Run the production block compiler on the whole loop. All addresses
are relative to the start of this loop, including the enclosing block's
exit, the bounds handler and the shared function exit. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Link LeanExe.X86.Native

def slotFrame : Frame :=
  ⟨0,0,3,0,1,4,List.replicate 13 .i64,[]⟩

def initial : Builder :=
  {labels := #[some 6307, some 6287, some 1272, none, none]}

def generateLoop (m : Wasm.Module) (p : Wasm.Program) :=
  (Native.sequence m slotFrame 8 [⟨2,0,[]⟩] [] [stmt p]).run initial

def region (b : Builder) (suffix : List UInt8) : Builder :=
  {b with code := ⟨⟨b.code.data.toList ++ suffix⟩⟩}

def rebuild (m : Wasm.Module) (p : Wasm.Program) (suffix : List UInt8) :
    Option (List UInt8 × Nat) := do
  let (some [], b) ← (generateLoop m p).toOption | none
  if b.code.size ≠ 1272 then none else pure ()
  let out ← (Native.link (region b suffix)).toOption
  return (out.data.toList.take 1272, b.slots)

def checkLoop (m : Wasm.Module) (o e : Disk) (next : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some pos =>
    let top := pos+(next-1190)
    let suffix := e.bytes (top+1272) 5036
    match rebuild m (core m) suffix with
    | none => false
    | some (code, slots) => slots == 16 && e.agrees top 1272 ⟨⟨code⟩⟩

/-- Compilation and fixups must both succeed. The suffix supplies the
actual span of linked text through the farthest external target. -/
def CompiledLoop (m : Wasm.Module) (p : Wasm.Program) (e : Disk) (top : Nat) : Prop :=
  ∃ b out, (Native.sequence m slotFrame 8 [⟨2,0,[]⟩] [] [stmt p]).run initial =
      .ok (some [], b) ∧ b.code.size = 1272 ∧ b.slots = 16 ∧
    Native.link {b with code := ⟨⟨b.code.data.toList ++ e.bytes (top+1272) 5036⟩⟩} =
      .ok out ∧ out.data.toList.take 1272 = e.bytes top 1272

theorem rebuild_eq {m : Wasm.Module} {p : Wasm.Program} {e : Disk} {top : Nat}
    {code : List UInt8} {slots : Nat}
    (run : rebuild m p (e.bytes (top+1272) 5036) = some (code, slots))
    (room : slots = 16) (bytes : code = e.bytes top 1272) : CompiledLoop m p e top := by
  unfold rebuild at run
  cases gen : generateLoop m p with
  | error msg => simp [gen, Except.toOption] at run
  | ok ret =>
    obtain ⟨stack, b⟩ := ret
    have size : b.code.size = 1272 := by
      by_cases bad : b.code.size = 1272
      · exact bad
      cases stack with
      | none => simp [gen, Except.toOption] at run
      | some st => cases st <;> simp [gen, Except.toOption, bad] at run
    cases stack with
    | none => simp [gen, Except.toOption] at run
    | some st =>
      cases st with
      | cons => simp [gen, Except.toOption] at run
      | nil =>
        simp [gen, Except.toOption, size] at run
        cases linked : Native.link (region b (e.bytes (top+1272) 5036)) with
        | error msg => simp [linked] at run
        | ok out =>
          simp [linked] at run
          exact ⟨b, out, gen, size, run.2.trans room, linked, run.1.trans bytes⟩

theorem compiled_loop {m : Wasm.Module} {o e : Disk} {next pos : Nat}
    (loc : locate o e .code = some pos) (ok : checkLoop m o e next = true) :
    CompiledLoop m (core m) e (pos+(next-1190)) := by
  simp only [checkLoop, loc] at ok
  split at ok
  · contradiction
  next code slots run =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    have eq := Disk.agrees_bytes ok.2
    exact rebuild_eq run ok.1 eq

#print axioms rebuild_eq
#print axioms compiled_loop

/-- The connected statement for a real executable. The compiler result
and the semantic guarantee refer to precisely the same file position. -/
def VerifiedLoop (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  ScalarCertificate src m o e start next ∧
  ∃ pos, locate o e .code = some pos ∧
    CompiledLoop m (core m) e (pos+(next-1190)) ∧
    ∀ base pre post sp n, 15 ≤ n →
      ScalarRun m (slice e pos (next-1190) base pre post sp n) (core m)

theorem verify_loop {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : ScalarCertificate src m o e start next) (ok : checkLoop m o e next = true) :
    VerifiedLoop src m o e start next := by
  obtain ⟨pos, loc, rules⟩ := h.2
  exact ⟨h, pos, loc, compiled_loop loc ok, fun base pre post sp n room =>
    (rules base pre post sp n room).2⟩

#print axioms verify_loop

end LeanExe.X86.Loop
