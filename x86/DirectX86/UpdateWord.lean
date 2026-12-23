-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from X86Demo.Proofs.Instructions to use a single read/write location.
module

public import X86Demo.Proofs.Instructions

/-! Unlocked read-modify-write of a single aligned, private word.
The data and stack segments are flat in ordinary 64-bit user mode.
Both translations of the destination must name the same physical bytes. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv

namespace LeanExe.X86.UpdateWord

theorem locations {space : AddressSpace} {f : Footprint} {m : Contents}
    {la : Nat} {bytes : List Byte}
    (rd : PointsTo space f m .read la bytes) (wr : PointsTo space f m .write la bytes) :
    space.loc .write la bytes.length = space.loc .read la bytes.length := by
  induction bytes generalizing la with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨_, r, _⟩ := rd.head
    obtain ⟨_, w, _⟩ := wr.head
    rw [List.length_cons, AddressSpace.loc_succ w, AddressSpace.loc_succ r,
      AddressSpace.address_unique w r, ih rd.tail wr.tail]

variable {s : WpEnv} {r : Regs} {x : InstrState} {addr old : U64} {g : Gpr}

def field (g : Gpr) : Address := ⟨.ds, .regs (some g) none, 32, .b64⟩

theorem locate {Q : Loc → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atField : r.gpr.get g + 32 = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (wr : PointsTo s.space s.footprint x.mem .write addr.toNat old.toBytes)
    (k : ∀ loc, loc = s.space.loc .write addr.toNat 8 → loc.length = 8 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (locateMem (field g) 8 .write) r x Q := by
  refine .bind (.done (a := addr) (r' := r) ?_ ?_)
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get g + 0#64 + 32#64)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atField
  have span : Span addr 8 := ⟨by omega, by omega⟩
  have flat (seg : Seg) (base : Segmentation.longModeBase r seg = 0#64) :
      Sem.locate seg addr 8 .write s.env r = Sem.locatePages addr 8 .write s.env r :=
    bind_done (o.linearAligned (.flat base span) span) rfl
  have same := Runs.slot o plain restarts wr rfl aligned low k
  unfold WpEnv.Runs at same
  rw [← (flat .ds rfl).trans (flat .ss rfl).symm] at same
  exact same

theorem load {loc : Loc} {Q : U64 → Regs → InstrState → Prop}
    (rd : PointsTo s.space s.footprint x.mem .read addr.toNat old.toBytes)
    (wr : PointsTo s.space s.footprint x.mem .write addr.toNat old.toBytes)
    (here : loc = s.space.loc .write addr.toNat 8) (eight : loc.length = 8)
    (whole : ∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false)
    (k : Q old r x) : s.Runs (Sem.load 64 loc) r x Q := by
  have whereRead : loc = s.space.loc .read addr.toNat old.toBytes.length :=
    here.trans (locations rd wr)
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨whereRead ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : old = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, eight, whereRead, rd.seen same, ofBytes_toBytes]
    simp [Bits.zext]
  rwa [value] at k

theorem store {loc : Loc} {v : U64} {Q : Unit → Regs → InstrState → Prop}
    (wr : PointsTo s.space s.footprint x.mem .write addr.toNat old.toBytes)
    (here : loc = s.space.loc .write addr.toNat 8) (eight : loc.length = 8)
    (whole : ∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false)
    (k : Q () r { x with mem := s.space.store x.mem addr.toNat v.toBytes }) :
    s.Runs (Sem.store loc v) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, length_toBytes, ← here, ← zip] at k
  rw [Physical.store, Physical.split, whole]
  exact ⟨(places ▸ permits_loc :), (places ▸ wr.writes :), k⟩

theorem update {op : U64 → U64} {Q : U64 → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atField : r.gpr.get g + 32 = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (rd : PointsTo s.space s.footprint x.mem .read addr.toNat old.toBytes)
    (wr : PointsTo s.space s.footprint x.mem .write addr.toNat old.toBytes)
    (k : Q old r { x with mem := s.space.store x.mem addr.toNat (op old).toBytes }) :
    s.Runs (loadThenStore (field g) op) r x Q := by
  refine .bind (locate o plain restarts atField aligned low wr fun loc here eight whole => ?_)
  refine .bind (load rd wr here eight whole ?_)
  refine .bind ?_
  refine ⟨trivial, fun again _ => ?_⟩
  cases again
  · exact .bind (.done rfl (.bind (store wr here eight whole k)))
  · exact .bind (locate o plain restarts atField aligned low wr fun _ locEq width tear =>
      .bind (store wr locEq width tear k))

#print axioms update

end LeanExe.X86.UpdateWord
