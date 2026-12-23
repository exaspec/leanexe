module

public import DirectX86.ControlSeries
public import DirectX86.ControlSites
public import DirectX86.ControlDepth

/-! Stack reservations are closed under the actual direct call graph.
The same address may be reused along sibling edges. For descendants,
the new stack pointer and remaining budget determine the next edge. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

abbrev Reservations := U64 → U64 → Nat → Depth → Prop

def Covers (r : Reservations) (bp balance : U64) (prog : Wasm.Program) (d : Depth) : Prop :=
  ∀ idx, .call idx ∈ prog → d.live → r bp balance idx d.child

def Backed (r : Reservations) (m : Wasm.Module) (im : Image) (e : Disk) (pos : Nat)
    (X : Setting) (v : MachineView) (base : Nat) (low p : U64) : Prop :=
  ∀ bp balance idx d, r bp balance idx d → ∀ target, im.entries[idx]? = some target →
    ∀ fn, m.funcs[idx-m.imports.length]? = some fn →
    let extra := extraWords m idx fn
    let len := (im.entries[idx+1]?.getD im.code.size) - target
    let size := readWord im.code (target+34)
    let charge := readWord im.code (target+1)
    charge ≤ balance.toNat ∧ base+target+len ≤ low.toNat ∧
    ∃ (sp frame bottom : U64) (saves tmp regs : Words), low.toNat ≤ bottom.toNat ∧
      Subframe e (pos+target) len size (size/8) X v (base+target) sp frame bp p saves tmp ∧
      Cells X (base+target) (e.codeSlice (pos+target) len) bottom extra regs v ∧
      bottom.toNat + 8*extra = frame.toNat ∧
      (p.toNat + 8 ≤ bottom.toNat ∨ sp.toNat + 24 ≤ p.toNat) ∧
      (im.verifyCall m (idx-m.imports.length) fn ≠ true →
        Covers r frame (balance - Bits.ofNat 64 charge) (fn.body ++ sites fn) d)

def Available (m : Wasm.Module) (im : Image) (e : Disk) (pos : Nat) (X : Setting) (v : MachineView)
    (base : Nat) (bp low p balance : U64) (prog : Wasm.Program) (d : Depth := .unlimited) : Prop :=
  ∃ r, Covers r bp balance prog d ∧ Backed r m im e pos X v base low p

variable {m : Wasm.Module} {im : Image} {e : Disk} {pos base : Nat} {r : Reservations}
    {X : Setting} {v w : MachineView} {bp low p balance : U64} {prog : Wasm.Program} {d : Depth}

theorem Backed.refresh (old : Backed r m im e pos X v base low p)
    (kernel : w.kernel = v.kernel)
    (code : ∀ {start : Nat} {bs : List Byte},
      PointsTo v.kernel.space X.footprint v.mem .execute start bs →
      start + bs.length ≤ low.toNat → start + bs.length ≤ p.toNat →
      PointsTo w.kernel.space X.footprint w.mem .execute start bs) :
    Backed r m im e pos X w base low p := by
  intro sp balance idx level booked target here fn lookup
  obtain ⟨paid, cover, inner, frame, bottom, _, _, _, depth, mapped, orig, adj, field, next⟩ :=
    old sp balance idx level booked target here fn lookup
  have text := code mapped.reserved.text (by rw [Disk.codeSliceLength]; exact cover)
    (by rw [Disk.codeSliceLength]; exact mapped.codeField)
  obtain ⟨saves, live⟩ := mapped.returnStack.reuse kernel text
  obtain ⟨tmp, fresh⟩ := mapped.reserved.reuse kernel text
  obtain ⟨regs, data⟩ := orig.reuse kernel text
  exact ⟨paid, cover, inner, frame, bottom, saves, tmp, regs, depth,
    ⟨live, fresh, mapped.adjacent, mapped.alloc, mapped.stack, mapped.field, mapped.codeField⟩,
    data, adj, field, next⟩

theorem Available.entry {a : IntRegs} {sp original : U64} {charge n : Nat}
    (av : Available m im e pos X v base bp low p balance prog d)
    (apart : v.kernel.space.Apart) (room : sp.toNat+24 < 2^47)
    (above : low.toNat ≤ bp.toNat) (stack : bp.toNat + 8*n ≤ sp.toNat)
    (writes : Outside X bp n (FrameContract.activeView v a sp p original charge) w) :
    Available m im e pos X w base bp low p balance prog d := by
  obtain ⟨r, covers, backed⟩ := av
  refine ⟨r, covers, backed.refresh writes.kernel ?_⟩
  intro start bs text safe field
  have fund := (Outside.budget (X := X) (p := p) apart
    (original - Bits.ofNat 64 charge)).keep text (.inl field)
  have saves := (Outside.saves (X := X) a (by exact apart) room).keep fund (.inl (by omega))
  exact writes.keep saves (.inl (by omega))

theorem Available.tail {pre rest : Wasm.Program} {idx : Nat}
    (av : Available m im e pos X v base bp low p balance (pre ++ .call idx :: rest) d) :
    Available m im e pos X v base bp low p balance rest d := by
  obtain ⟨r, covers, backed⟩ := av
  exact ⟨r, fun j h => covers j (List.mem_append_right _ (List.mem_cons_of_mem _ h)), backed⟩

#print axioms Backed.refresh
#print axioms Available.entry

end LeanExe.X86.Native.Control
