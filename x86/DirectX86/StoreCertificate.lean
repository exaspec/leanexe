module

public import DirectX86.NullCertificate
public import DirectX86.StoreRun

/-! The store linking a child to the pending list. Its fault target
is the same handler as for the read of that child pointer. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Bounds

def storeDelta : Nat := 0x1422

theorem store_patch :
    Native.put32 (storeBytes 13 0 0).toByteArray 36 storeDelta =
      (storeBytes 13 0 storeDelta).toByteArray := by
  unfold Native.put32
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

theorem pending_store :
    Writes (storeBytes 13 0 storeDelta) failure 13 0 storeDelta :=
  store_run (by decide +kernel)

def storeSite (o e : Disk) (next : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some pos =>
    let top := pos+(next-1190)
    e.agrees (top+1093) 55 ⟨⟨storeBytes 13 0 storeDelta⟩⟩ &&
    e.agrees (top+6287) 10 ⟨⟨failure⟩⟩

def StoreCertificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  NullCertificate src m o e start next ∧ (dropArm m)[23]? = some (.store64 0) ∧
  ∃ pos, locate o e .code = some pos ∧
    let top := pos+(next-1190)
    let bytes := e.bytes (top+1093) 55
    CompiledLoop m (core m) e top ∧
    (∀ (f : Native.Frame) b, f.locals.length = 13 →
      (Native.plain m f 0 [.i64, .i32] (.store64 0)).run b =
        .ok ([], reserveStore b f 13 0)) ∧
    Native.put32 (storeBytes 13 0 0).toByteArray 36 storeDelta = bytes.toByteArray ∧
    Writes bytes (e.bytes (top+6287) 10) 13 0 storeDelta

theorem certify_store {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : NullCertificate src m o e start next)
    (source : (dropArm m)[23]? = some (.store64 0)) (mem : m.memory.isNone = false)
    (checked : storeSite o e next = true) :
    StoreCertificate src m o e start next := by
  obtain ⟨pos, loc, produced, _⟩ := h.2
  simp only [storeSite, loc, Bool.and_eq_true] at checked
  let top := pos+(next-1190)
  have eq : storeBytes 13 0 storeDelta = e.bytes (top+1093) 55 := Disk.agrees_bytes checked.1
  have fault : failure = e.bytes (top+6287) 10 := Disk.agrees_bytes checked.2
  refine ⟨h, source, pos, loc, produced, fun f b size =>
    emit_store64 m f 0 [] b 0 mem (by decide) size (by decide), ?_⟩
  rw [← eq, ← fault]
  exact ⟨store_patch, pending_store⟩

#print axioms store_patch
#print axioms pending_store
#print axioms certify_store

end LeanExe.X86.Loop
