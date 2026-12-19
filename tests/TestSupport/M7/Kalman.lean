module

public import Library.Numerics.Filters.Kalman.Uart
public import TestSupport.M7.Qemu
public import LeanExe.M7.Board
public import Verified.Reflect.Command

@[expose] public section
namespace TestSupport.M7.Kalman
open LeanExe.M7 LeanExe.Native Library.Numerics.Filters.Kalman

verified_compile (pages := 1) (cap := 1) compiled := [readReq, writeReq, tick, poll, cmsdk, usart]

theorem ports : ({ name := "cmsdk", funcIdx := 6 } : Wasm.Export) ∈ compiled.module.exports ∧
    ({ name := "usart", funcIdx := 7 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

def qemuImage : GenM (List UInt8) := do
  let code ← bootProgram Qemu.boot compiled.module 6 [51203] Qemu.stackLimit Qemu.devBase
  return bootBytes Qemu.boot code

def boardImage : GenM (List UInt8) :=
  LeanExe.M7.Nucleo.image compiled.module 7 [51203]

#print axioms compiled.cmsdk.implements
#print axioms compiled.usart.implements
end TestSupport.M7.Kalman
