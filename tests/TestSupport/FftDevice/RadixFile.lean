module

public import TestSupport.FftDevice.Sequence
public import TestSupport.FftDevice.File

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

def Checked (bytes : ByteArray) : Prop :=
  ∃ code, (String.fromUTF8? bytes).bind LeanExe.PTX.Module.parse = some code ∧ Transforms code

theorem verify {bytes : ByteArray} (same : kernel.print.toUTF8 = bytes) : Checked bytes :=
  ⟨kernel, Device.decode _ _ same (kernel.parse_print wf), transforms⟩

#print axioms verify

end Library.Numerics.Fourier.Fft.Radix
