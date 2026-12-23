module

public import DirectX86.NullRun

/-! From the same linked file, identify the null check and both
unconditional jumps. Use the existing 210-byte read proof in place. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Link LeanExe.X86.Slot

def dropArm (m : Wasm.Module) : Wasm.Program :=
  match ((childArm m)[11]? : Option Wasm.Instruction) with
  | some (.iff 0 0 drop [] [] []) => drop
  | _ => []

def nullOK (o e : Disk) (start next : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some pos =>
    let body := pos+(next-1190)+86
    body + 171 == pos+start &&
    e.agrees body 171 ⟨⟨maskPrefix⟩⟩ &&
    e.agrees (body+381) 67 ⟨⟨nullPrefix⟩⟩ &&
    e.agrees (body+1099) 5 ⟨⟨jumpZero⟩⟩

theorem nullable {m : Wasm.Module} {src : ByteArray} {o e : Disk} {start next pos : Nat}
    (read : ChildRead src m o e start next) (loc : locate o e .code = some pos)
    (types : (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some slotFrame.locals)
    (ok : nullOK o e start next = true)
    (base pre post sp n) (room : 16 ≤ n) :
    Nullable m (slice e pos (next-1190) base pre post sp n) := by
  simp only [nullOK, loc, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨whereRead, first⟩, second⟩, jump⟩ := ok
  obtain ⟨_, _, q, one, two, three, position, bytes, _, _, _, proof⟩ := read
  have same := Option.some.inj (position.symm.trans loc)
  subst q
  let off := pos+(next-1190)+86
  have head : maskPrefix = e.bytes off 171 := Disk.agrees_bytes first
  have check : nullPrefix = e.bytes (off+381) 67 := Disk.agrees_bytes second
  have endJump : jumpZero = e.bytes (off+1099) 5 := Disk.agrees_bytes jump
  refine ⟨one, two, three, e.bytes (off+448) 651, by simp [Disk.bytes], ?_, ?_⟩
  · simp only [slice]
    change off + 171 = pos + start at whereRead
    rw [e.split off 1099 5, e.split off 448 651, e.split off 381 67,
      e.split off 171 210, whereRead, bytes, nullCode, nullBytes, head, check, endJump]
    simp only [List.append_assoc]
  · intro ps ls ws params locals obj idx
    apply proof slotFrame ps ls n ws types params locals room
    · simpa [params, locals] using obj
    · simpa [params, locals] using idx

def NullCertificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  VerifiedLoop src m o e start next ∧
  ∃ pos, locate o e .code = some pos ∧
    CompiledLoop m (core m) e (pos+(next-1190)) ∧
    ∀ base pre post sp n, 16 ≤ n →
      EmptyRun m (slice e pos (next-1190) base pre post sp n) (core m)

theorem verify_null {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (verified : VerifiedLoop src m o e start next)
    (types : (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some slotFrame.locals)
    (source : core m = nullBody (dropArm m))
    (ok : nullOK o e start next = true) :
    NullCertificate src m o e start next := by
  obtain ⟨pos, loc, produced, _⟩ := verified.2
  obtain ⟨p, hp, shapes⟩ := verified.1.2
  obtain ⟨q, hq, loops⟩ := verified.1.1.2.2
  have eq := Option.some.inj (hp.symm.trans loc)
  have eq' := Option.some.inj (hq.symm.trans loc)
  subst p q
  refine ⟨verified, pos, loc, produced, ?_⟩
  intro base pre post sp n room
  have valid := (loops base pre post sp n (by omega)).1
  have shape := (shapes base pre post sp n (by omega)).1
  have code := nullable verified.1.1.1.1 loc types ok base pre post sp n room
  rw [source]
  intro α
  exact empty_run valid shape code room (dropArm m) (α := α)

#print axioms nullable
#print axioms verify_null

end LeanExe.X86.Loop
