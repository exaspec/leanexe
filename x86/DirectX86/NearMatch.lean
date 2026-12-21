module

public import DirectX86.WordForm
public import DirectX86.LocalPath

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {base : Nat} {op : Instr}

def text (im : Image) := im.code.data.toList.map UInt8.toBitVec

theorem text_size (im : Image) : (text im).length = im.code.size := by simp [text]

theorem Slice.matches (h : Slice im p xs)
    (enc : xs.map UInt8.toBitVec ∈ Bytes.portable op) :
    matchesOp (text im) p xs.length op = true := by
  simp only [matchesOp, text_size, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  exact ⟨h.bound, by rwa [text, ← List.map_drop, ← List.map_take, h.eq]⟩

theorem Relative.target (edge : Relative z im p xs l)
    (mark : z.labels[l]? = some (some q)) (base : Nat) :
    pc base q - pc base (p+xs.length+4) =
      Bits.sext 64 (BitVec.ofNat 32 (readWord im.code (p+xs.length))) := by
  have equal := (edge.toTarget mark).1
  let x := BitVec.ofNat 32 (readWord im.code (p+xs.length))
  change ((p+xs.length+4 : Nat) : Int) + x.toInt = (q : Int) at equal
  have add : ((base+q : Nat) : Int) = ((base+(p+xs.length+4) : Nat) : Int) + x.toInt := by omega
  unfold pc Bits.ofNat
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, add, BitVec.ofInt_add,
    BitVec.add_comm, BitVec.add_sub_cancel]
  rfl

theorem Relative.code {k : Bits 64 → Instr} (edge : Relative z im p xs l)
    (enc : ∀ x : Bits 32, xs.map UInt8.toBitVec ++ x.toBytes ∈ Bytes.portable (k (x.sext 64)))
    (mark : z.labels[l]? = some (some q)) (base : Nat) :
    matchesOp (text im) p (xs.length+4) (k (pc base q - pc base (p+xs.length+4))) = true := by
  rw [edge.target mark]
  have h := edge.opcode.append (Bytes.read_slice edge.fits)
  have len : (xs ++ word (readWord im.code (p+xs.length))).length = xs.length + 4 := by
    rw [List.length_append]; rfl
  have bytes := h.matches (op := k (Bits.sext 64 (BitVec.ofNat 32
      (readWord im.code (p+xs.length))))) (by
    rw [List.map_append, Bytes.word_map (Bytes.read_lt _ _)]
    exact enc _)
  rw [len] at bytes
  exact bytes

theorem Relative.jump (h : Relative z im p [0xe9] l) (mark : z.labels[l]? = some (some q))
    (base : Nat) :
    matchesOp (text im) p 5 (.branch (.jmp .b64 (pc base q - pc base (p+5)))) = true :=
  h.code (k := fun x => .branch (.jmp .b64 x)) Bytes.jump mark base

theorem Relative.call (h : Relative z im p [0xe8] l) (mark : z.labels[l]? = some (some q))
    (base : Nat) :
    matchesOp (text im) p 5 (.branch (.call .b64 (pc base q - pc base (p+5)))) = true :=
  h.code (k := fun x => .branch (.call .b64 x)) Bytes.call mark base

theorem Relative.branch (c : Cond) (h : Relative z im p [0x0f,0x80+(condCode c).toUInt8] l)
    (mark : z.labels[l]? = some (some q)) (base : Nat) :
    matchesOp (text im) p 6 (.branch (.jcc c .b64 (pc base q - pc base (p+6)))) = true :=
  h.code (k := fun x => .branch (.jcc c .b64 x)) (Bytes.branch c) mark base

#print axioms Relative.call
#print axioms Relative.branch

end LeanExe.X86.Native.Interval
