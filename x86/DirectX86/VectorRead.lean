module

public import DirectX86.DispatchFD

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

theorem lowBytes (w : U64) : w.toBytes.take 4 = Bits.toBytes (w.setWidth 32) := by
  change [w.lane 8 0, w.lane 8 1, w.lane 8 2, w.lane 8 3] =
    [Bits.lane (w.setWidth 32) 8 0, Bits.lane (w.setWidth 32) 8 1,
      Bits.lane (w.setWidth 32) 8 2, Bits.lane (w.setWidth 32) 8 3]
  simp only [List.cons.injEq, and_true, Bits.lane, Bits.slice, Bits.zext,
    ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

variable {X : Setting} {s : Site} {v : MachineView} {im : Native.Image}
    {m : Wasm.Module} {args : List Wasm.Value} {i : Nat} {n : UInt32}

structure Arg32 (X : Setting) (v : MachineView) (ptr : U64) (i : Nat) (n : UInt32) : Prop where
  low : (ptr + Bits.ofNat 64 (8*i)).toNat + 4 ≤ 2^47
  align : (ptr + Bits.ofNat 64 (8*i)).toNat % 8 + 4 ≤ 8
  held : PointsTo v.kernel.space X.footprint v.mem .read (ptr + Bits.ofNat 64 (8*i)).toNat
    (Bits.toBytes n.toBitVec)

theorem vector_aligned (placed : Placed s m im) (pos : 0 < s.count) : s.vector.toNat % 8 = 0 :=
  placed.aligned s.args (List.mem_cons_of_mem _ List.mem_cons_self)
    (by change 8*s.count ≠ 0; omega)

theorem arg32 (placed : Placed s m im) (pos : 0 < s.count)
    (vec : VectorAt X v s.vector args) (found : args[i]? = some (.i32 n)) :
    Arg32 X v s.vector i n := by
  have aligned := vector_aligned placed pos
  have limit := vec.1
  have lt := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨w, (eq : w.setWidth 32 = n.toBitVec), h⟩ := vec.2 _ _ found
  have addr : (s.vector + Bits.ofNat 64 (8*i)).toNat = s.vector.toNat + 8*i := by
    unfold Bits.toNat at limit ⊢
    simp only [Bits.ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  constructor
  · rw [addr]
    omega
  · rw [addr]
    omega
  · rw [addr, ← eq, ← lowBytes]
    exact h.take 4

theorem startHead {α} {st : Wasm.Store α} {a : IntRegs} {idx : Nat}
    (code : HostCode X v) (enter : Prepared m im idx X s args st a v)
    (target : a.rip = pc base 0) (index : (a.gpr.get .rdx).toNat = idx)
    (pos : 0 < s.count) (firstArg : args[0]? = some (.i32 n)) :
    Path X (fun b w => w = v ∧ Head s a idx n b) a v := by
  have limit := enter.params.1
  have lt := (List.getElem?_eq_some_iff.mp firstArg).1
  obtain ⟨w, (lo : w.setWidth 32 = n.toBitVec), h⟩ := enter.params.2 _ _ firstArg
  exact first code target enter.inst enter.arg index enter.df (by omega)
    (vector_aligned enter.placed pos) h lo

#print axioms lowBytes
#print axioms arg32
#print axioms startHead

end LeanExe.X86.StaticSum
