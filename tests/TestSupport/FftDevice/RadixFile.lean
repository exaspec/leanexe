module

public import TestSupport.FftDevice.GatherSequence
public import TestSupport.FftDevice.File

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

def Checked (bytes : ByteArray) : Prop :=
  ∃ code, (String.fromUTF8? bytes).bind LeanExe.PTX.Module.parse = some code ∧ Transforms code

theorem verify {bytes : ByteArray} (same : kernel.print.toUTF8 = bytes) : Checked bytes :=
  ⟨kernel, Device.decode _ _ same (kernel.parse_print wf), transforms⟩

#print axioms verify

namespace Gather

def Checked (first rest : ByteArray) : Prop :=
  ∃ a b, (String.fromUTF8? first).bind LeanExe.PTX.Module.parse = some a ∧
    (String.fromUTF8? rest).bind LeanExe.PTX.Module.parse = some b ∧ Transforms a b

theorem verify {first rest : ByteArray} (a : kernel.print.toUTF8 = first)
    (b : Radix.kernel.print.toUTF8 = rest) : Checked first rest :=
  ⟨kernel, Radix.kernel, Device.decode _ _ a (kernel.parse_print wf),
    Device.decode _ _ b (Radix.kernel.parse_print Radix.wf), transforms⟩

#print axioms verify

end Gather

end Library.Numerics.Fourier.Fft.Radix
