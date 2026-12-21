module

public import DirectX86.RegisterBranch

/-! Relocatable register execution with fresh scratch words directly
below RSP. Recursive calls may overwrite dead slots, but every word
already pushed by the caller must survive. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

variable {df : Bool} {bytes : List Byte} {i j start n d k arity : Nat} {a : IntRegs} {v initial : MachineView}
    {sp : U64} {ws : Words} {X : Setting} {g base : Registers} {post : IntRegs → MachineView → Prop}

def steps (args : Fin arity → UInt64) : Tree arity → Nat
  | .arg _ | .const _ => 1
  | .un _ x => 1 + steps args x
  | .bin _ l r => 2 + steps args l + 1 + steps args r
  | .selectNegative t y z =>
    (if (t.close args).eval.toBitVec.msb then 1 else 0) + 2 + 3 + steps args t +
      1 + steps args y + 1 + steps args z

theorem unary (op : UnOp) :
    Native.SetsKeepingDF (op.instr .rax) .rax (fun g => (op.eval (.ofBitVec (g.get .rax))).toBitVec) := by
  cases op <;> rintro _ _ _ _ k r _ rfl <;> refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl

theorem Cursor.tree (t : Tree arity) {args : Fin arity → UInt64}
    (inputs : ∀ i, base.get (reg i) = (args i).toBitVec)
    (c : Cursor X start bytes sp n initial df i g ws a v)
    (enc : Span bytes i j t.code) (kept : Kept base g)
    (rsp : g.get .rsp = addr sp d) (top : d ≤ n) (room : Native.peak t ≤ d)
    (next : ∀ b w r us, Cursor X start bytes sp n initial df j r us b w →
      Kept base r → r.get .rsp = addr sp d → r.get .rax = (t.close args).eval.toBitVec →
      (∀ h, d ≤ h → us h = ws h) → Reaches X post k b w) :
    Reaches X post (k + steps args t) a v := by
  induction t generalizing i j d g ws a v k with
  | arg u =>
    exact c.sets enc .mov fun b w cur =>
      next b w _ _ cur kept.rax rsp ((kept.input u).trans (inputs u)) (fun _ _ => rfl)
  | const x =>
    exact c.sets enc .movImm fun b w cur =>
      next b w _ _ cur kept.rax rsp rfl (fun _ _ => rfl)
  | un op x ih =>
    obtain ⟨_, sub, opCode⟩ := Span.split (x := x.code) (y := [op.instr .rax]) enc
    rw [steps, ← Nat.add_assoc]
    exact ih c sub kept rsp top room fun _ _ _ _ cur h s y same =>
      cur.sets opCode (unary op) fun _ _ final =>
        next _ _ _ _ final h.rax s (by erw [y]; rfl) same
  | bin op l r ihl ihr =>
    simp only [Native.peak] at room
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    simp only [Tree.code, List.append_assoc] at enc
    obtain ⟨_, right, rest⟩ := enc.split
    obtain ⟨_, pushOp, rest⟩ := rest.head
    obtain ⟨_, left, rest⟩ := Span.split (x := l.code) (y := [pop .rcx, op.instr .rax .rcx]) rest
    obtain ⟨_, popOp, binOp⟩ := rest.head
    simp only [steps, ← Nat.add_assoc]
    refine ihr c right kept rsp top (by omega) fun _ _ g1 ws1 cur h s y same => ?_
    refine cur.save pushOp s (by omega) fun _ _ saved => ?_
    refine ihl saved left h.rsp rfl (by omega) (by omega) fun _ _ g2 ws2 cur h s x intact => ?_
    refine cur.restore popOp s (by omega) fun _ _ loaded => ?_
    refine loaded.sets binOp (Slot.binaryDF op) fun _ _ final =>
      next _ _ _ _ final h.rsp.rcx.rax rfl ?_ ?_
    · have word : ws2 d = UInt64.ofBitVec (g1.get .rax) := by rw [intact d (Nat.le_refl _)]; simp [put]
      simp [Table.get_set, word, x, y, Tree.close, Expr.eval]
      <;> rfl
    · intro u hu
      rw [intact u (by omega), put, ite_eq_right (by omega), same u hu]
  | selectNegative test yes no iht ihy ihn =>
    simp only [Native.peak] at room
    obtain ⟨d, rfl⟩ : ∃ z, d = z + 2 := ⟨d-2, by omega⟩
    simp only [Tree.code, List.append_assoc] at enc
    obtain ⟨_, last, rest⟩ := enc.split
    obtain ⟨_, saveLast, rest⟩ := rest.head
    obtain ⟨_, first, rest⟩ := Span.split (x := yes.code) rest
    obtain ⟨_, saveFirst, rest⟩ := rest.head
    obtain ⟨_, condition, rest⟩ := Span.split (x := test.code) rest
    obtain ⟨_, copy, rest⟩ := rest.head
    obtain ⟨_, popYes, rest⟩ := rest.head
    obtain ⟨_, popNo, branch⟩ := rest.head
    simp only [steps, ← Nat.add_assoc]
    refine ihn c last kept rsp top (by omega) fun _ _ g1 ws1 cur h s z same => ?_
    refine cur.save saveLast s (by omega) fun _ _ saved => ?_
    refine ihy saved first h.rsp rfl (by omega) (by omega) fun _ _ g2 ws2 cur h s y same2 => ?_
    refine cur.save saveFirst s (by omega) fun _ _ saved => ?_
    refine iht saved condition h.rsp rfl (by omega) (by omega) fun _ _ g3 ws3 cur h s t same3 => ?_
    refine cur.sets copy .mov fun _ _ tmp => ?_
    refine tmp.restore popYes (d := d) s (by omega) fun _ _ u => ?_
    refine u.restore popNo (d := d+1) rfl (by omega) fun _ _ v => ?_
    have Y : ws3 d = UInt64.ofBitVec (g2.get .rax) := by rw [same3 d (Nat.le_refl _)]; simp [put]
    have Z : ws3 (d+1) = UInt64.ofBitVec (g1.get .rax) := by
      rw [same3 (d+1) (by omega), put, ite_eq_right (by omega), same2 (d+1) (Nat.le_refl _)]
      simp [put]
    rw [← t]
    refine v.choose branch fun _ _ final => ?_
    simp [Register.choose, Table.get_set] at final
    split at final
    · next neg =>
      change BitVec.msb (g3.get .rax) = true at neg
      refine next _ _ _ _ final h.r8.rsp.rcx.rsp.rax.rax rfl ?_ ?_
      · simp [Table.get_set, Tree.close, Expr.eval, ← t, neg, Y, y]
      · intro u hu
        rw [same3 u (by omega), put, ite_eq_right (by omega), same2 u (by omega),
          put, ite_eq_right (by omega), same u hu]
    · next pos =>
      change ¬BitVec.msb (g3.get .rax) = true at pos
      refine next _ _ _ _ final h.r8.rsp.rcx.rsp.rax rfl ?_ ?_
      · simp [Table.get_set, Tree.close, Expr.eval, ← t, pos, Z, z]
      · intro u hu
        rw [same3 u (by omega), put, ite_eq_right (by omega), same2 u (by omega),
          put, ite_eq_right (by omega), same u hu]

#print axioms Cursor.tree

end LeanExe.X86.Register
