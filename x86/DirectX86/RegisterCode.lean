module

public import DirectX86.RuntimeFrame
public import DirectX86.Interval
public import DirectX86.WordDF

/-! Locate the code emitted for an open register expression at an
arbitrary offset in a mapped function. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

/-- Half-open offsets into one unchanged instruction stream. -/
structure Span (bytes : List Byte) (first last : Nat) (code : Code) : Prop where
  bound : last ≤ bytes.length
  encoded : code.all encodes = true
  after : last = first + (assemble code).length
  backed : ∃ rest, bytes.drop first = assemble code ++ rest

variable {bytes : List Byte} {i j off mid endOff start n k : Nat} {x y : Code}
    {instr : Instr} {a : IntRegs} {v : MachineView} {sp : U64} {ws : Words} {X : Setting}

theorem Span.split (h : Span bytes i j (x ++ y)) :
    ∃ mid, Span bytes i mid x ∧ Span bytes mid j y := by
  obtain ⟨bound, ok, size, rest, same⟩ := h
  rw [List.all_append, Bool.and_eq_true] at ok
  rw [assemble_append, List.length_append, ← Nat.add_assoc] at size
  rw [assemble_append, List.append_assoc] at same
  refine ⟨i + (assemble x).length, ⟨by omega, ok.1, rfl, _, same⟩, bound, ok.2, size, rest, ?_⟩
  rw [← List.drop_drop, same, List.drop_left]

theorem Span.one (h : Span bytes i j [instr]) :
    ∃ len, j = i + len ∧ Encoded bytes i len instr := by
  obtain ⟨bound, ok, size, rest, same⟩ := h
  simp only [List.all_cons, encodes, Bool.and_eq_true, Option.isSome_iff_exists] at ok
  obtain ⟨part, op⟩ := ok.1
  simp [assemble, op] at size same
  refine ⟨_, size, size ▸ bound, ?_⟩
  rw [same, List.take_left, op]

/-- Retain the original mapping and a frame rule across intermediate
writes. The expression's scratch cells may be below the local frame. -/
structure Cursor (X : Setting) (start : Nat) (bytes : List Byte) (sp : U64) (n : Nat)
    (initial : MachineView) (df : Bool) (off : Nat) (g : Registers) (ws : Words)
    (a : IntRegs) (v : MachineView) : Prop where
  rip : a.rip = pc start off
  regs : a.gpr = g
  cells : Cells X start bytes sp n ws v
  outside : Outside X sp n initial v
  direction : a.flags.df = df

variable {df : Bool} {initial : MachineView} {g : Registers} {dest : Gpr} {value : Registers → U64}
  {post : IntRegs → MachineView → Prop}

theorem Cursor.sets (c : Cursor X start bytes sp n initial df i g ws a v)
    (enc : Span bytes i j [instr]) (op : Native.SetsKeepingDF instr dest value)
    (next : ∀ b w, Cursor X start bytes sp n initial df j (g.set dest (value g)) ws b w →
      Reaches X post k b w) :
    Reaches X post (k+1) a v := by
  obtain ⟨len, rfl, opCode⟩ := enc.one
  refine Dispatch.next c.cells.text c.cells.low opCode c.rip fun _ _ _ _ _ =>
    op _ _ _ _ fun _ same => next _ _ ⟨rfl, ?_, c.cells, c.outside, same.trans c.direction⟩
  simp [IntRegs.set, c.regs]

theorem addr_succ (sp : U64) (d : Nat) : addr sp (d+1) = addr sp d + 8 := by
  simp only [addr, disp, Bits.ofNat, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Cursor.save {d : Nat} (c : Cursor X start bytes sp n initial df i g ws a v)
    (enc : Span bytes i j [push .rax]) (rsp : g.get .rsp = addr sp (d+1)) (room : d < n)
    (next : ∀ b w, Cursor X start bytes sp n initial df j (g.set .rsp (addr sp d))
      (put ws d (.ofBitVec (g.get .rax))) b w → Reaches X post k b w) :
    Reaches X post (k+1) a v := by
  obtain ⟨len, rfl, opCode⟩ := enc.one
  obtain ⟨align, low⟩ := c.cells.limits room
  have write := c.cells.data d room .write (.inr rfl)
  refine Dispatch.next c.cells.text c.cells.low opCode c.rip fun _ _ _ plain restarts =>
    .push plain restarts align low ?_ write rfl (next _ _ ⟨rfl, ?_, ?_, ?_, c.direction⟩)
  · rw [addr_succ] at rsp
    exact (congrArg (fun r => r.get Gpr.rsp) c.regs).trans rsp
  · simp [IntRegs.set, c.regs]
  · rw [← c.regs]
    exact c.cells.update room (.ofBitVec (a.gpr.get .rax))
  · exact c.outside.trans (c.cells.outside room (.ofBitVec (a.gpr.get .rax)))

theorem Cursor.restore {d : Nat} (c : Cursor X start bytes sp n initial df i g ws a v)
    (enc : Span bytes i j [pop dest]) (rsp : g.get .rsp = addr sp d) (room : d < n)
    (next : ∀ b w, Cursor X start bytes sp n initial df j
      ((g.set .rsp (addr sp (d+1))).set dest (ws d).toBitVec) ws b w → Reaches X post k b w) :
    Reaches X post (k+1) a v := by
  obtain ⟨len, rfl, opCode⟩ := enc.one
  obtain ⟨align, low⟩ := c.cells.limits room
  have read := c.cells.data d room .read (.inl rfl)
  refine Dispatch.next c.cells.text c.cells.low opCode c.rip fun _ _ _ plain restarts =>
    .pop plain restarts align low ?_ read (next _ _ ⟨rfl, ?_, c.cells, c.outside, c.direction⟩)
  · exact (congrArg (fun r => r.get Gpr.rsp) c.regs).trans rsp
  · simp [IntRegs.set, c.regs, addr_succ]

#print axioms Cursor.sets
#print axioms Cursor.save
#print axioms Cursor.restore

end LeanExe.X86.Register
