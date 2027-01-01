import DirectX86.RegisterLoop

def main : IO Unit :=
  IO.FS.writeBinFile "build/registers/register.bin" RegisterLoop.Amd64.bytes
