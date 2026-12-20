module

public import DirectX86.TypedSpan

/-! Typed argument reads, including the intervening MOV EAX,EAX for
i32 and f32. The input slot can contain a nonzero upper half. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {ws : Words} {n i j off : Nat} {text : List Byte} {t : ValueType}
    {ps ts : List ValueType}

def castOK (text : List Byte) (off i j : Nat) :=
  matchesOp text off 8 (load .rax (disp i)) &&
  matchesOp text (off+8) 2 truncateA && matchesOp text (off+10) 8 (store (disp j))

private theorem clipped (x : UInt64) :
    (x.toBitVec.setWidth 32).setWidth 64 = (low32 x).toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [low32, BitVec.toNat_setWidth]

def unaryOK (text : List Byte) (off i j len : Nat) (inst : Instr) :=
  matchesOp text off 8 (load .rax (disp i)) &&
  matchesOp text (off+8) len inst && matchesOp text (off+8+len) 8 (store (disp j))

theorem Runs.unarySets {len : Nat} {inst : Instr} (f : U64 → U64) (g : UInt64 → UInt64)
    (sets : Sets inst .rax (fun regs => f (regs.get .rax)))
    (correct : ∀ x : UInt64, f x.toBitVec = (g x).toBitVec)
    (src : i < n) (dst : j < n) (checked : unaryOK text off i j len inst = true) :
    Runs text n off (off+8+len+8) ws (put ws j (g (ws i))) := by
  intro X start sp a v init
  obtain ⟨rip, rsp, cells⟩ := init
  simp only [unaryOK, Bool.and_eq_true] at checked
  obtain ⟨⟨read, cast⟩, write⟩ := checked
  obtain ⟨align, low⟩ := cells.limits src
  obtain ⟨align', low'⟩ := cells.limits dst
  refine Path.more (n := 2) (Q := Arrived X start text sp n
    (put ws j (g (ws i))) (off+8+len+8) a v) ?_ (fun _ _ post => .done post)
  refine Slot.step cells.text cells.low read rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) align low
      (cells.data i src _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low cast rfl fun _ _ _ _ _ => sets _ _ _ _ fun _ => ?_
  refine Slot.step cells.text cells.low write rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws j).toBitVec) plain restarts ?_ align' low'
      (cells.data j dst _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, correct, updated] using
      cells.update dst (g (ws i))
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, correct, updated] using
      cells.outside dst (g (ws i))

theorem Runs.unary {len : Nat} {inst : Instr} (f : U64 → U64) (g : UInt64 → UInt64)
    (sets : ∀ {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop},
      Q (a.set .rax (f (a.gpr.get .rax))) x.mem → s.Computes inst a x Q)
    (correct : ∀ x : UInt64, f x.toBitVec = (g x).toBitVec)
    (src : i < n) (dst : j < n) (checked : unaryOK text off i j len inst = true) :
    Runs text n off (off+8+len+8) ws (put ws j (g (ws i))) := by
  refine Runs.unarySets f g ?_ correct src dst checked
  intro s a x Q k
  exact sets (k a.flags)

theorem Runs.cast (src : i < n) (dst : j < n) (checked : castOK text off i j = true) :
    Runs text n off (off+18) ws (put ws j (low32 (ws i)).toUInt64) := by
  exact Runs.unary (len := 2) (inst := truncateA) (fun x => (x.setWidth 32).setWidth 64)
    (fun x => (low32 x).toUInt64) truncate clipped src dst checked

def short (t : ValueType) := t == .i32 || t == .f32
def readOK (text : List Byte) (off i j : Nat) (t : ValueType) :=
  if short t then castOK text off i j else checkFill text off j (.localWord i)
def width (t : ValueType) := if short t then 18 else 16

theorem Runs.get (src : i < n) (dst : j < n) (valid : scalar t = true)
    (ok : readOK text off i j t = true) :
    Runs text n off (off+width t) ws (put ws j (bits (decode t (ws i)))) := by
  cases t <;> try contradiction
  case i32 => exact Runs.cast src dst ok
  case f32 => exact Runs.cast src dst ok
  all_goals
    intro X start sp a v init
    exact .more (fillFramed (arg := .localWord i) (dst := j) init src dst ok)
      fun _ _ post => .done post

theorem Span.get (get : ps[i]? = some t) (valid : scalar t = true)
    (room : ps.length+ts.length < n)
    (ok : readOK text off i (ps.length+ts.length) t = true) :
    Span text ps n off (off+width t) ts (t :: ts) [.localGet i] ts.length 0 := by
  apply Span.one
  intro ws vs fits
  have src := (List.getElem?_eq_some_iff.mp get).choose
  have enc : Encodes t (bits (decode t (ws i))) (decode t (ws i)) := by
    cases t <;> try contradiction
    all_goals constructor
  refine ⟨_, _, fits.push enc, Holds.push fits.length.ge Holds.refl, ?_, Runs.get (by omega) room valid ok⟩
  intro α fuel m st host
  rw [execOne.eq_def]
  simp only [state, Locals.get, params_length, ite_eq_left src, params_get get,
    params_keep (Nat.le_add_right _ _)]

#print axioms Runs.cast
#print axioms Span.get

end LeanExe.X86.Native.Typed
