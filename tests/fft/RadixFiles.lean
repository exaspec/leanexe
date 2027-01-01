import TestSupport.FftDevice.RadixFile
import LeanExe.Pipeline.FileBytes

open Library.Numerics.Fourier.Fft

set_option maxRecDepth 100000

def radix.bytes : ByteArray := binary_file% "radix.ptx"

local macro "check_printed_bytes" : tactic =>
  `(tactic| first | decide +kernel | fail "Kernel check of the printed PTX failed")

theorem radix.encoded : Radix.kernel.print.toUTF8 = radix.bytes :=
  Device.print_bytes (cs := LeanExe.PTX.renderChars Radix.kernel.tokens)
    (by check_printed_bytes)

theorem radix.file : Radix.Checked radix.bytes := Radix.verify radix.encoded

#print axioms radix.file
