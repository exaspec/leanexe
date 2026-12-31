module

public import TestSupport.FftDevice.Kernels
public import LeanExe.WGSL.MemoryModelProof

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Device

open LeanExe.Source (Arg)
open LeanExe.WGSL (arrayWords)

def arguments (h w s : UInt64) (xs : Array UInt64) : List Arg :=
  [.word h, .word w, .word s, .array xs]

theorem web_fit (h w s : UInt64) (xs : Array UInt64) (fit : xs.size < 2 ^ 29) :
    web.spec.Fits (arguments h w s xs) xs.size := by
  refine ⟨rfl, ?_, ?_, fit⟩
  · simp [arguments]; exact fit
  · exact ⟨xs, rfl, rfl⟩

theorem web_dispatch (h w s : UInt64) (xs : Array UInt64)
    (factor : h.toNat * s.toNat = 2 ^ 28) (fit : xs.size < 2 ^ 29)
    (output : Array UInt32) (size : output.size = 2 + 2 * xs.size)
    (l : output[0]? = some (UInt32.ofNat xs.size)) (hi : output[1]? = some 0)
    (count : Nat) (cover : xs.size ≤ count) (bound : count ≤ 2 ^ 32) :
    let buffers := (arguments h w s xs).map Arg.wgslBuffer
    webTranspose.dispatch buffers output count =
        some (arrayWords (move h w xs)) ∧
      webTranspose.RaceFree buffers output.size count := by
  have exec := web.dispatch_value _ (.cons h (.cons w (.cons s (.cons xs .nil))))
    _ (compiled.moveScaled.denote_eq h w s xs) xs.size
    (web_fit h w s xs fit) output size l hi count cover bound
  have encode : web.encode = @id UInt64 := rfl
  rw [encode, scaled_eq _ _ _ _ factor fit, Array.map_id_fun] at exec
  exact exec

theorem ptx_launch (h w s : UInt64) (xs : Array UInt64)
    (factor : h.toNat * s.toNat = 2 ^ 28) (fit : xs.size < 2 ^ 29)
    (ys : Array UInt64) (size : ys.size = xs.size) (blocks block : Nat) (hb : 0 < block)
    (hb32 : block < 2 ^ 32) (hbl : blocks < 2 ^ 32) (cover : xs.size ≤ blocks * block)
    (bound : blocks * block < 2 ^ 60) :
    Verified.PTX.LaunchMeets ptxTranspose (arguments h w s xs) xs.size ys blocks block
      (move h w xs) := by
  have exec := nvidia.executions_eq _ (.cons h (.cons w (.cons s (.cons xs .nil))))
    _ (compiled.moveScaled.denote_eq h w s xs) xs.size
    (web_fit h w s xs fit) ys size blocks block hb hb32 hbl cover bound
  have encode : nvidia.encode = @id UInt64 := rfl
  rw [encode, scaled_eq _ _ _ _ factor fit, Array.map_id_fun] at exec
  exact exec

theorem web_meets (h w s : UInt64) (xs : Array UInt64)
    (factor : h.toNat * s.toNat = 2 ^ 28) (fit : xs.size < 2 ^ 29)
    (output : Array UInt32) (size : output.size = 2 + 2 * xs.size)
    (l : output[0]? = some (UInt32.ofNat xs.size)) (hi : output[1]? = some 0)
    (count : Nat) (cover : xs.size ≤ count) (bound : count ≤ 2 ^ 32) :
    let buffers := (arguments h w s xs).map Arg.wgslBuffer
    LeanExe.WGSL.Dispatch.Meets ⟨webTranspose, buffers, output, count⟩ (arrayWords (move h w xs)) := by
  obtain ⟨run, free⟩ := web_dispatch h w s xs factor fit output size l hi count cover bound
  exact LeanExe.WGSL.Dispatch.meets _ run free

#print axioms web_dispatch
#print axioms web_meets
#print axioms ptx_launch

end Library.Numerics.Fourier.Fft.Device
