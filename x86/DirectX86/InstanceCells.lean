module

public import DirectX86.BodyState
public import DirectX86.GlobalWord

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Bounds

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {a b : IntRegs} {v w : MachineView} {args : List Wasm.Value} {st : Wasm.Store α}
    {idx start size n : Nat} {q : U64} {code : List Byte} {f : StackMap s size}
    {x : UInt64} {ws : Words}

theorem typed.length {vs ts} (h : typed vs ts) : vs.length = ts.length := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp_all [typed]
  | cons v vs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      exact congrArg Nat.succ (ih (show hasType v t ∧ typed vs ts from h).2)

theorem Shape.length (h : Shape m st) : st.globals.globals.length = m.globals.length := by
  simpa using h.types.length

theorem Prepared.argument (call : Prepared m im idx X s args st a v)
    {i : Nat} (arg : args[i]? = some (.i64 x)) (room : i < s.count) :
    word X v (s.vector.toNat+8*i) x.toBitVec := by
  obtain ⟨y, rep, rd⟩ := call.params.2 i _ arg
  obtain ⟨z, held⟩ := call.writable i room
  have right := (held .read (.inl rfl)).values
  have eq : z.toBytes = y.toBytes := right.symm.trans rd.values
  change y = x.toBitVec at rep
  unfold word at *
  rw [eq, rep] at held
  exact held

theorem Data.first {l : Instance} {funds : U64} (d : Data m X l st v funds)
    (head : st.globals.globals[0]? = some (.i64 x)) :
    word X v l.globals.toNat x.toBitVec := by
  obtain ⟨y, rep, held⟩ := d.global 0 _ head
  change y = x.toBitVec at rep
  exact rep ▸ held

theorem firstCell (bank : Cells X start code q n ws w) (pos : 0 < n) :
    word X w q.toNat (ws 0).toBitVec := by
  have val := bank.data 0 pos
  rw [bank.address pos, Nat.mul_zero, Nat.add_zero] at val
  exact val

theorem Placed.one {off : Nat} (h : Placed s m im)
    (mem : (⟨q.toNat, 8*n⟩ : Region) ∈ s.data m) (room : 0 < n)
    (text : start + code.length ≤ s.code + im.code.size)
    (held : word X w q.toNat x.toBitVec) (atPC : At X start code f.bp (size/8) ws off b w) :
    Cells X start code q 1 (fun _ => x) w := by
  have nonempty : (⟨q.toNat, 8*n⟩ : Region).size ≠ 0 := Nat.ne_of_gt (by change 0 < 8*n; omega)
  have lo : q.toNat + 8*n < 2^47 := h.low _ (List.mem_cons_of_mem _ mem)
  refine ⟨atPC.2.2.apart, Nat.le_trans text (h.afterCode _ mem nonempty),
    h.aligned _ mem nonempty, by omega, atPC.2.2.text, ?_⟩
  intro i lt
  have : i = 0 := by omega
  subst i
  rw [show addr q 0 = q by simp [addr, disp, Bits.ofNat]]
  exact held

theorem Placed.remote (h : Placed s m im)
    (mem : (⟨q.toNat, 8*n⟩ : Region) ∈ [s.args, s.globals m, s.heap m]) (room : 0 < n) :
    clear s.localByte ⟨q.toNat, 8⟩ := by
  let r : Region := ⟨q.toNat, 8*n⟩
  have stack : s.stack.apart r := h.stack (by
    rcases List.mem_cons.mp mem with e | tail
    · exact List.mem_cons.mpr (.inl e)
    · exact .tail _ (.tail _ tail))
  have context : s.context.apart r := by
    rcases List.mem_cons.mp mem with e | rest
    · rw [show r = s.args from e]
      exact (h.args (by simp)).symm
    exact h.context rest
  intro i hit
  have inside : r.contains i := by simp only [r, Region.contains] at *; omega
  rintro (p | p)
  · exact stack.exclude p inside
  · exact context.exclude (Site.in_context p) inside

theorem clear.separate (sep : clear s.localByte ⟨q.toNat, 8⟩) (f : StackMap s size) :
    Separate f.bp (size/8) q := by
  have := f.top
  have := f.base
  have := f.bottom
  by_cases h : q.toNat ≤ f.bp.toNat
  · left
    apply Nat.le_of_not_gt
    intro bad
    exact sep f.bp.toNat ⟨h, bad⟩ (.inl (by simp only [Region.contains, Site.stack]; omega))
  right
  apply Nat.le_of_not_gt
  intro bad
  exact sep q.toNat ⟨Nat.le_refl _, by simp⟩ (.inl (f.inner (by
    simp only [Region.contains, StackMap.scratch]; omega)))

theorem Placed.table (h : Placed s m im)
    (ptr : a.gpr.get .r12 = s.instancePtr.base)
    (d : Data m X s.instancePtr st v s.budget) (change : Writes X s.localByte v w) :
    Readable X w (a.gpr.get .r12 + 24) s.instancePtr.globals := by
  have := h.instance_low
  have := h.instance_align
  have sum : (a.gpr.get .r12 + 24).toNat = s.instancePtr.base.toNat + 24 := by
    rw [ptr]
    have : BitVec.toNat s.instancePtr.base + 48 < 2^47 := h.instance_low
    simp [BitVec.toNat_add]
    omega
  unfold Readable
  rw [sum]
  refine ⟨by omega, by omega, change.keep (d.table _ (.inl rfl)) ?_⟩
  change clear _ ⟨_, 8⟩
  rintro i hit (stack | debit)
  · apply (h.stack (r := s.context) (by simp)).exclude stack
    simp only [Region.contains, Site.context] at *
    omega
  · simp only [Region.contains, Site.debit] at hit debit
    omega

#print axioms Placed.one
#print axioms Placed.table

end LeanExe.X86.Execution
