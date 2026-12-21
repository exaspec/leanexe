module

public import DirectX86.CarryFit

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

def LabelAt (v : View) (l p : Nat) := v.labels.labels[l]? = some (some p)

def Join (v : View) (p dst : Nat) :=
  p = dst ∨ ∃ l, Relative v.labels v.image p [0xe9] l ∧ LabelAt v l dst

inductive Remainder (v : View) (m : Module) (targets : List Target)
    (base : Nat) (expected : Stack) (stop : Nat) : Stack → Program → Nat → Prop where
  | pass {a b : Builder} {d : Nat} {s : Stack} {prog : Program} {out : Option Stack}
      (pending : Pending v m d targets base s prog a out b)
      (check : ∀ t, out = some t → t = expected)
      (join : Join v b.code.size stop) :
      Remainder v m targets base expected stop s prog a.code.size
  | endAt : Remainder v m targets base expected stop expected [] stop

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}

theorem Join.travel (h : Join v p q) : ∃ steps, Travel v.image n p q ws ws steps := by
  rcases h with rfl | ⟨l,edge,mark⟩
  · exact ⟨0,Travel.same⟩
  · exact ⟨1,edge.travel mark⟩

theorem Checked.remainder {a b : Builder} {d : Nat}
    (h : Checked v m d targets s prog expected a b) (join : Join v b.code.size stop) :
    Remainder v m targets s.length expected stop s prog a.code.size := by
  obtain ⟨_,_,_,pending,check⟩ := h.pending
  exact .pass pending check join

theorem Remainder.nil (h : Remainder v m targets base expected stop s [] p) :
    s = expected ∧ Join v p stop := by
  cases h with
  | endAt => exact ⟨rfl,.inl rfl⟩
  | pass pending check join =>
    obtain ⟨eq,rfl⟩ := pending.nil
    exact ⟨check _ eq,join⟩

theorem Remainder.cons {op : Instruction}
    (h : Remainder v m targets base expected stop s (op::prog) p) :
    ∃ d a b out, p = a.code.size ∧ Pending v m d targets base s (op::prog) a out b ∧
      (∀ t, out = some t → t = expected) ∧ Join v b.code.size stop := by
  cases h with
  | pass pending check join => exact ⟨_,_,_,_,rfl,pending,check,join⟩

theorem Remainder.plain {op : Instruction}
    (h : Remainder v m targets base expected stop s (op::prog) p)
    (kind : Slot.straight op = true) :
    ∃ a b t, p = a.code.size ∧ Seen v (Native.plain m v.frame base s op) a t b ∧
      Remainder v m targets base expected stop t prog b.code.size := by
  obtain ⟨_,_,_,_,rfl,pass,check,join⟩ := h.cons
  obtain ⟨t,b,one,rest⟩ := pass.plain kind
  exact ⟨_,b,t,rfl,one,.pass rest check join⟩

#print axioms Remainder.plain

end LeanExe.X86.Native.Interval
