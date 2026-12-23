module

public import DirectX86.ReadsCompose

/-! An aligned 64-bit store through a base register. Preserve both code and
frame permissions and expose the new word for further operations. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def storeAt (base src : Gpr) (d : U64) : Instr :=
  .move (.mov .b64 (.mem ⟨.ds, .regs (some base) none, d, .b64⟩ (.reg (.low src))))

def writeData := storeAt .rax .rcx 0

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {p value : U64}

theorem storeAt_run {base src : Gpr} {d : U64}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atResult : a.gpr.get base + d = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat value.toBytes)
    (k : Q a (s.space.store x.mem p.toNat (a.gpr.get src).toBytes)) :
    s.Computes (storeAt base src d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (a := p) (r' := r) ?_ ?_))))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get base + 0#64 + d)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) atResult
  have span : Span p 8 := ⟨by omega, by omega⟩
  have flat (seg : Seg) (base : Segmentation.longModeBase r seg = 0#64) :
      Sem.locate seg p 8 .write s.env r = Sem.locatePages p 8 .write s.env r :=
    bind_done (o.linearAligned (.flat base span) span) rfl
  have storeData {val : U64} {P : Unit → Regs → InstrState → Prop}
      (post : P () r { x with mem := s.space.store x.mem p.toNat val.toBytes }) :
      s.Runs (Sem.locate .ds p 8 .write) r x fun loc r y => s.Runs (Sem.store loc val) r y P := by
    have same := Runs.storeSlot (v := val) (Q := P) plain restarts aligned low o held rfl post
    unfold WpEnv.Runs at same
    rw [← (flat .ds rfl).trans (flat .ss rfl).symm] at same
    exact same
  exact storeData ⟨rfl, _, rfl, k⟩

theorem store_data (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atResult : a.gpr.get .rax = p)
    (aligned : p.toNat % 8 = 0) (low : p.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat value.toBytes)
    (k : Q a (s.space.store x.mem p.toNat (a.gpr.get .rcx).toBytes)) :
    s.Computes writeData a x Q :=
  storeAt_run plain restarts ((BitVec.add_zero _).trans atResult) aligned low held k

def Writable (X : Setting) (v : MachineView) (p word : U64) : Prop :=
  Readable X v p word ∧ PointsTo v.kernel.space X.footprint v.mem .write p.toNat word.toBytes

def writeAt (v : MachineView) (p word : U64) : MachineView :=
  { v with mem := v.kernel.space.store v.mem p.toNat word.toBytes }

variable {X : Setting} {start n : Nat} {code : List Byte} {sp : U64} {ws : Words} {v : MachineView}

theorem write_frame (h : Cells X start code sp n ws v) (sep : Separate sp n p)
    (text : start + code.length ≤ p.toNat ∨ p.toNat + 8 ≤ start) (word : U64) :
    Cells X start code sp n ws (writeAt v p word) := by
  refine ⟨h.apart, h.before, h.aligned, h.room, h.text.store_outside h.apart text, ?_⟩
  intro i hi k access
  refine (h.data i hi k access).store_outside h.apart ?_
  change (addr sp i).toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ (addr sp i).toNat
  rw [h.address hi]
  unfold Separate at sep
  omega

theorem write_word (h : Writable X v p value) (apart : v.kernel.space.Apart) (word : U64) :
    Writable X (writeAt v p word) p word ∧ Outside X p 1 v (writeAt v p word) := by
  have holds (k : AccessKind)
      (old : PointsTo v.kernel.space X.footprint v.mem k p.toNat value.toBytes) :
      PointsTo v.kernel.space X.footprint (writeAt v p word).mem k p.toNat word.toBytes := by
    have now := old.store (bytes := word.toBytes) h.2 apart (Nat.le_refl _)
    rw [show word.toBytes.length = 8 from rfl, show value.toBytes.drop 8 = [] from rfl,
      List.append_nil] at now
    exact now
  exact ⟨⟨⟨h.1.1, h.1.2.1, holds .read h.1.2.2⟩, holds .write h.2⟩,
    ⟨rfl, rfl, fun held sep => held.store_outside apart sep⟩⟩

#print axioms storeAt_run
#print axioms store_data
#print axioms write_frame
#print axioms write_word

end LeanExe.X86.Bounds
