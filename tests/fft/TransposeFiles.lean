import TestSupport.FftDevice.File
import LeanExe.Pipeline.FileBytes

open Library.Numerics.Fourier.Fft.Device

set_option maxRecDepth 100000

def web.bytes : ByteArray := binary_file% "move.wgsl"
def ptx.bytes : ByteArray := binary_file% "move.ptx"

local macro "check_printed_bytes" : tactic =>
  `(tactic| first | decide +kernel | fail "Kernel check of the printed bytes failed")

theorem web.encoded : webTranspose.print.toUTF8 = web.bytes :=
  print_bytes (cs := LeanExe.WGSL.renderChars webTranspose.tokens) (by check_printed_bytes)

theorem ptx.encoded : ptxTranspose.print.toUTF8 = ptx.bytes :=
  print_bytes (cs := LeanExe.PTX.renderChars ptxTranspose.tokens) (by check_printed_bytes)

theorem web.file : WebFile web.bytes := web_file web.encoded
theorem ptx.file : PtxFile ptx.bytes := ptx_file ptx.encoded

#print axioms web.file
#print axioms ptx.file
