module

public import DirectX86.StoreSpan
public import DirectX86.ReadsCompose

/-! Any number of guarded reads followed by one guarded store.
The handler is shared. Each read only needs the initial memory. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

abbrev Requests := List (U64 × UInt64)

def Available (X : Setting) (r : IntRegs) (v : MachineView) (sp : U64) (n pages : Nat)
    (xs : Requests) : Prop :=
  ∀ x ∈ xs, External X v (r.gpr.get .r12) x.1 sp n pages x.2

def ReadWrite (n : Nat) (ws us : Words) (bytes : List UInt8) (steps : Nat) (xs : Requests)
    (offset : U64) (pages : Nat) (old val : U64) (handler : Nat) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte) (base : U64),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    At X start code sp n ws pre.length r v →
    Available X r v sp n pages xs →
    Place X r v sp n start code.length pages offset base old →
    start + pre.length + handler + 20 < 2^47 →
    Reaches X (fun b w => At X start code sp n us (pre.length+bytes.length) b w ∧
      preserve r b ∧ Update X sp n (offset+base) val v w) steps r v

variable {n k j pages handler next : Nat} {ws us ts : Words} {one two : List UInt8}
  {old val offset addr : U64} {x : UInt64} {xs : Requests}

theorem Changes.start (h : Changes n ws us one k offset pages old val handler) :
    ReadWrite n ws us one k [] offset pages old val handler := by
  intro X pc sp r v pre post base _ init _
  exact h X pc sp r v pre post base init

theorem ReadWrite.prepend (h : ReadWrite n us ts two j xs offset pages old val next)
    (first : Reads n ws us one k addr pages x handler)
    (same : one.length + next = handler) :
    ReadWrite n ws ts (one ++ two) (j+k) ((addr,x)::xs) offset pages old val handler := by
  intro X start sp r v pre post base code init reads place room
  simp only [code, List.map_append, List.append_assoc] at init place ⊢
  refine (first X start sp r v pre (two.map UInt8.toBitVec ++ post) init
    (reads (addr,x) (.head _)) room).bind ?_
  rintro b w ⟨atB, regs, out⟩
  have avail : Available X b w sp n pages xs :=
    fun y hy => (reads y (.tail _ hy)).frame regs out
  have run := h X start sp b w (pre ++ one.map UInt8.toBitVec) post base
  simp only [List.append_assoc, List.length_append, List.length_map, Nat.add_assoc] at run place ⊢
  refine (run atB avail (place.keep regs out) (by omega)).mono ?_
  rintro c u ⟨atC, keep, d, e, before, stored, after⟩
  exact ⟨atC, fun g a f q => (keep g a f q).trans (regs g a f q),
    d, e, out.trans before, stored, after⟩

#print axioms Changes.start
#print axioms ReadWrite.prepend

end LeanExe.X86.Bounds
