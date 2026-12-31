module

public import TestSupport.FftDevice.Execution
public import TestSupport.FftDevice.WellFormed
public import LeanExe.Encoding.DecodeCorrect.Basic

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Device

open LeanExe.Source (Arg)
open LeanExe.WGSL (arrayWords)

abbrev Run := UInt64 → UInt64 → UInt64 → Array UInt64 → Array UInt64 → Prop

def Transposes (run : Run) : Prop :=
  ∀ (a : ℕ) (w : UInt64), a ≤ 28 →
    let h := UInt64.ofNat (2^a)
    let s := UInt64.ofNat (2^(28-a))
    (∀ xs : Array UInt64, xs.size < 2^29 →
      let ys := move h w xs
      run h w s xs ys ∧ ys.size = xs.size ∧
      (xs.size = 2 * w.toNat * 2^a → ∀ i < 2^a, ∀ j < w.toNat, ∀ e < 2,
        ys[2 * 2^a * j + (2*i+e)]! = xs[2 * w.toNat * i + (2*j+e)]!)) ∧
    (∀ xs : Array Float, xs.size < 2^29 →
      run h w s (xs.map Float.toBits) ((Rectangle.transpose h w xs).map Float.toBits))

theorem transposes {run : Run}
    (correct : ∀ h w s : UInt64, ∀ xs : Array UInt64,
      h.toNat * s.toNat = 2^28 → xs.size < 2^29 → run h w s xs (move h w xs)) :
    Transposes run := by
  intro a w ha
  constructor
  · intro xs fit
    refine ⟨correct _ _ _ xs (power ha) fit, ?_, ?_⟩
    · rw [move, LeanExe.Dialect.build_size, LeanExe.Dialect.size_toUInt64 _ (by omega)]
    · intro sz i hi j hj e he
      have h := move_get sz (by omega) hi hj he
      rw [UInt64.ofNat_toNat] at h
      exact h
  · intro xs fit
    rw [← move_eq]
    exact correct _ _ _ _ (power ha) (by simpa using fit)

def webRun (m : LeanExe.WGSL.Module) : Run := fun h w s xs ys =>
  let buffers := (arguments h w s xs).map Arg.wgslBuffer
  ∀ (output : Array UInt32), output.size = 2 + 2*xs.size →
    output[0]? = some (UInt32.ofNat xs.size) → output[1]? = some 0 →
    ∀ count : ℕ, xs.size ≤ count → count ≤ 2^32 →
      LeanExe.WGSL.Dispatch.Meets ⟨m, buffers, output, count⟩ (arrayWords ys)

def ptxRun (m : LeanExe.PTX.Module) : Run := fun h w s xs ys =>
  ∀ (output : Array UInt64), output.size = xs.size →
    ∀ blocks block : ℕ, 0 < block → block < 2^32 → blocks < 2^32 →
      xs.size ≤ blocks * block → blocks * block < 2^60 →
      Verified.PTX.LaunchMeets m (arguments h w s xs) xs.size output blocks block ys

def WebFile (bytes : ByteArray) : Prop :=
  ∃ m, (String.fromUTF8? bytes).bind LeanExe.WGSL.Module.parse = some m ∧ Transposes (webRun m)

def PtxFile (bytes : ByteArray) : Prop :=
  ∃ m, (String.fromUTF8? bytes).bind LeanExe.PTX.Module.parse = some m ∧ Transposes (ptxRun m)

private theorem decode {α : Type} (parse : String → Option α) (text : String)
    {bytes : ByteArray} (same : text.toUTF8 = bytes) {m : α} (ok : parse text = some m) :
    (String.fromUTF8? bytes).bind parse = some m := by
  rw [← same, Wasm.Encoding.Decoder.fromUTF8?_toUTF8]
  exact ok

theorem web_file {bytes : ByteArray} (same : webTranspose.print.toUTF8 = bytes) :
    WebFile bytes :=
  ⟨webTranspose, decode _ _ same (webTranspose.parse_print_of_wfb web_ready),
    transposes web_meets⟩

theorem ptx_file {bytes : ByteArray} (same : ptxTranspose.print.toUTF8 = bytes) :
    PtxFile bytes :=
  ⟨ptxTranspose, decode _ _ same (ptxTranspose.parse_print PTXProof.ptx_ready),
    transposes ptx_launch⟩

theorem print_bytes {cs : List Char} {bytes : ByteArray}
    (same : (cs.flatMap String.utf8EncodeChar == bytes.data.toList) = true) :
    (String.ofList cs).toUTF8 = bytes := by
  have eq : cs.flatMap String.utf8EncodeChar = bytes.data.toList := beq_iff_eq.mp same
  change (cs.flatMap String.utf8EncodeChar).toByteArray = bytes
  exact ByteArray.ext (Array.toList_inj.mp (List.toList_data_toByteArray.trans eq))

#print axioms print_bytes
#print axioms web_file
#print axioms ptx_file

end Library.Numerics.Fourier.Fft.Device
