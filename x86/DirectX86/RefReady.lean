module

public import DirectX86.RefBody

/-! Resources for the remaining fields. No execution premise. A scalar
requires no heap access. After a write, only the resources still needed
for the suffix must be available. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {s : Snapshot α} {X : Setting} {l : Layout} {base : U64}
  {r b : IntRegs} {v w : MachineView}

def Snapshot.dest (s : Snapshot α) (base : U64) := sum (s.header 40) 0 + base

structure Field (l : Layout) (s : Snapshot α) : Prop where
  mask : s.ls[6]? = some (.i64 (s.ws 7))
  object : s.ls[2]? = some (.i64 (s.ws 3))
  marked : bit (s.ws 7) (s.ws 9) ≠ 0
  pages : s.st.mem.pages ≤ 65536
  low : l.start + l.pre.length + 6307 < 2^47
  safe : (loadIndex s.ws).toNat + 8 ≤ s.st.mem.pages * 65536

structure Resources (X : Setting) (l : Layout) (base : U64) (s : Snapshot α)
    (r : IntRegs) (v : MachineView) : Prop where
  field : Field l s
  head : s.ls[1]? = some (.i64 (s.ws 2))
  live : Live s
  reads : Available X r v l.sp l.n s.st.mem.pages s.requests
  place : Place X r v l.sp l.n l.start l.text.length s.st.mem.pages (sum (s.header 40) 0) base 1

theorem Resources.frame (h : Resources X l base s r v) (regs : preserve r b)
    (out : Outside X l.sp l.n v w) : Resources X l base s b w :=
  ⟨h.field, h.head, h.live, fun x hx => (h.reads x hx).frame regs out, h.place.keep regs out⟩

inductive Ready (X : Setting) (l : Layout) (base : U64) : Invariant α where
  | done {s : Snapshot α} {r v} (endOfFields : s.ws 9 = s.ws 6) : Ready X l base s r v
  | scalar {s : Snapshot α} {r v} (mask : s.ls[6]? = some (.i64 (s.ws 7)))
      (clear : bit (s.ws 7) (s.ws 9) = 0) (next : Ready X l base s.skip.inc r v) :
      Ready X l base s r v
  | null {s : Snapshot α} {r : IntRegs} {v} (f : Field l s) (nil : s.child = 0)
      (ptr : External X v (r.gpr.get .r12) (sum (loadIndex s.ws) 0) l.sp l.n s.st.mem.pages 0)
      (next : Ready X l base s.nullRead.inc r v) : Ready X l base s r v
  | link {s : Snapshot α} {r v} (h : Resources X l base s r v)
      (next : ∀ w, Update X l.sp l.n (s.dest base) (s.ws 2).toBitVec v w →
        Ready X l base s.linked.inc r w) : Ready X l base s r v

theorem Ready.frame (h : Ready X l base s r v) (regs : preserve r b)
    (out : Outside X l.sp l.n v w) : Ready X l base s b w := by
  induction h generalizing b w with
  | done eq => exact .done eq
  | scalar mask clear _ ih => exact .scalar mask clear (ih regs out)
  | null f nil ptr _ ih => exact .null f nil (ptr.frame regs out) (ih regs out)
  | link res _ ih =>
    refine .link (res.frame regs out) ?_
    rintro t ⟨u, z, before, stored, after⟩
    exact ih t ⟨u, z, out.trans before, stored, after⟩ regs .refl

#print axioms Resources.frame
#print axioms Ready.frame

end LeanExe.X86.Loop
