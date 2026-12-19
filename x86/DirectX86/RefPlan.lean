module

public import DirectX86.RefMap
public import DirectX86.RefRun

/-! Sufficient conditions on the initial machine alone. The input
description follows the functional walk, never a native transition. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {s : Snapshot α} {X : Setting} {l : Layout} {base : U64}
  {r : IntRegs} {v w : MachineView} {past : List U64}

structure Inputs (X : Setting) (l : Layout) (base : U64) (r : IntRegs)
    (v : MachineView) (past : List U64) (s : Snapshot α) : Prop where
  field : Field l s
  head : s.ls[1]? = some (.i64 (s.ws 2))
  live : Live s
  ctx : Initial X l past v (r.gpr.get .r12) base s.st.mem.pages
  reads : ∀ x ∈ s.requests, Readable X v (x.1+base) x.2.toBitVec ∧ Fresh l past (x.1+base)
  write : Writable X v (s.dest base) 1
  text : l.start + l.text.length ≤ (s.dest base).toNat ∨ (s.dest base).toNat + 8 ≤ l.start

theorem Inputs.resources (h : Inputs X l base r v past s) (keep : Retains X l past v w) :
    Resources X l base s r w := by
  have last : (sum (s.header 40) 0, (1 : UInt64)) ∈ s.requests := by
    simp [Snapshot.requests]
  exact ⟨h.field, h.head, h.live,
    fun x hx => h.ctx.external keep (h.reads x hx).1 (h.reads x hx).2,
    h.ctx.place keep (h.reads _ last).2 h.write h.text⟩

inductive Plan (X : Setting) (l : Layout) (base : U64) (r : IntRegs) (v : MachineView) :
    List U64 → Snapshot α → Prop where
  | done {s : Snapshot α} {ps} (eq : s.ws 9 = s.ws 6) : Plan X l base r v ps s
  | scalar {s : Snapshot α} {ps} (mask : s.ls[6]? = some (.i64 (s.ws 7)))
      (clear : bit (s.ws 7) (s.ws 9) = 0) (next : Plan X l base r v ps s.skip.inc) :
      Plan X l base r v ps s
  | null {s : Snapshot α} {ps} (f : Field l s) (nil : s.child = 0)
      (ctx : Initial X l ps v (r.gpr.get .r12) base s.st.mem.pages)
      (ptr : Readable X v (sum (loadIndex s.ws) 0 + base) 0)
      (free : Fresh l ps (sum (loadIndex s.ws) 0 + base))
      (next : Plan X l base r v ps s.nullRead.inc) : Plan X l base r v ps s
  | link {s : Snapshot α} {ps} (h : Inputs X l base r v ps s)
      (next : Plan X l base r v (s.dest base :: ps) s.linked.inc) : Plan X l base r v ps s

theorem Plan.after (h : Plan X l base r v past s) (keep : Retains X l past v w) :
    Ready X l base s r w := by
  induction h generalizing w with
  | done eq => exact .done eq
  | scalar mask clear _ ih => exact .scalar mask clear (ih keep)
  | null f nil ctx ptr free _ ih => exact .null f nil (ctx.external keep ptr free) (ih keep)
  | link data _ ih => exact .link (data.resources keep) fun _ update => ih (keep.update update)

theorem Plan.ready (h : Plan X l base r v [] s) : Ready X l base s r v :=
  h.after (fun _ _ _ _ data => data)

theorem Plan.run {m : Wasm.Module} {p : Wasm.Program} (h : Plan X l base r v [] s)
    (scan : ScanRun m l p) (env : Wasm.HostEnv α) (fuel : Nat)
    (idx : Indexed s) (le : s.ws 9 ≤ s.ws 6) (enough : s.remaining + 2 ≤ fuel)
    (init : l.Here X 0 s.ws r v) :
    let t := s.walk s.remaining
    Path X (fun b w => Indexed t ∧ t.ws 9 = s.ws 6 ∧ t.ws 6 = s.ws 6 ∧
      l.Here X 1272 (tested t.ws) b w ∧ preserve r b ∧ History X l base s v s.remaining w ∧
      Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env = .Break 0 t.st t.frame) r v :=
  scan env X base s r v fuel idx h.ready le enough init

#print axioms Inputs.resources
#print axioms Plan.ready
#print axioms Plan.run

end LeanExe.X86.Loop
