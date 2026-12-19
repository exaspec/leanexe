module

public import DirectX86.CallFile

/-! A checked linked function implements Wasm.run from its actual
entry to its caller's return address, for arbitrary argument words. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def checkCall (obj exe : Disk) (idx k size charge : Nat) (body : List UInt8) : Bool :=
  match obj.entries, locate obj exe .code with
  | some entries, some code =>
    match entries[idx]? with
    | some off =>
      let pos := code + off
      let stop := entries[idx+1]?.getD (obj.length 1)
      let bytes := Native.argumentsBytes k ++ (body ++ Copy.normalBytes k)
      off + (exitAt k body + 21) == stop &&
        exe.read (pos+34) 4 == size && exe.read (pos+1) 4 == charge &&
        (List.range k).all Copy.checkArg && Copy.checkResult k &&
        exe.agrees (pos+38) bytes.length bytes.toByteArray
    | _ => false
  | _, _ => false

def RunsLinked (exe : Disk) (pos len size charge k n steps : Nat)
    (mod : Wasm.Module) (idx : Nat) : Prop :=
  ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
    {sp base p q balance : U64} {caller args scratch : Words},
    MappedCall exe pos len size n X a v start m sp base p q balance caller args scratch →
    Budget.restartSafe X.config → charge ≤ balance.toNat → k ≤ m → 0 < m →
    ∃ y : UInt64,
      Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance base sp m args y) steps a v ∧
      ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
        Wasm.run (fuel+1) mod idx st (arguments k args).reverse host = .Success [.i64 y] st

theorem arguments_placed (k : Nat) (ws args : Words) :
    arguments k (Copy.placed ws args k) = arguments k args := by
  apply List.map_congr_left
  intro i hi
  simp [Copy.placed, List.mem_range.mp hi]

theorem StackArtifact.call {src : ByteArray} {mod : Wasm.Module} {obj exe : Disk}
    {i : Nat} {fn : Wasm.Function} {k n size charge : Nat} {t : Slot.Expr}
    (h : StackArtifact src mod obj exe i fn k n t) (room : k < n)
    (ok : checkCall obj exe (mod.imports.length+i) k size charge (t.bytes k) = true) :
    let idx := mod.imports.length + i
    let len := exitAt k (t.bytes k) + 21
    ∃ entries code off, obj.entries = some entries ∧ locate obj exe .code = some code ∧
      entries[idx]? = some off ∧ off + len = entries[idx+1]?.getD (obj.length 1) ∧
      RunsLinked exe (code+off) len size charge k n (4 + t.steps + 2*k + 14) mod idx := by
  obtain ⟨_, _, guarded, atFn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bytes, semantics⟩ := h
  rw [← bytes] at semantics
  obtain ⟨entries, code, table, loc, _, all⟩ := guarded
  obtain ⟨off, entry, _, _, frame⟩ := all i fn atFn
  simp only [checkCall, table, loc, entry, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨stop, length⟩, amount⟩, get⟩, put⟩, same⟩ := ok
  have bodyEq := Disk.agrees_bytes same
  rw [List.toList_data_toByteArray] at bodyEq
  have mapped : exe.codeSlice (code+off+38) (Copy.window k (t.bytes k)).length =
      Copy.window k (t.bytes k) := by
    unfold Disk.codeSlice Copy.window
    simp only [List.length_append, List.length_map] at bodyEq ⊢
    rw [← bodyEq, List.map_append, List.map_append]
  rw [length, amount, ← stop, show off + (exitAt k (t.bytes k) + 21) - 21 =
    off + exitAt k (t.bytes k) by omega, ← Nat.add_assoc] at frame
  refine ⟨entries, code, off, table, loc, entry, stop, ?_⟩
  intro X a v start m sp base p q balance caller args scratch setup policy enough params space
  obtain ⟨us, _, _, interval, run⟩ := semantics (Copy.placed scratch args k)
  rw [arguments_placed] at run
  exact ⟨us k, Copy.invoke frame policy enough (setup.layout mapped) ⟨get, put⟩
    params space room interval, run⟩

#print axioms StackArtifact.call

end LeanExe.X86.Link
