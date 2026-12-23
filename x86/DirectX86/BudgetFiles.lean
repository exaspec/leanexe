import DirectX86.BudgetFile
import DirectX86.MaddFile
import DirectX86.ModuleFiles
import DirectX86.SumFile
import DirectX86.SumFpFile
import DirectX86.CopyFile

/-! Check the stack budget decision at all defined entries of each linked
module, including internal helpers and the command entry functions. -/

namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem Madd.budgets : Budget.Guarded Madd.source Madd.obj Madd.exe :=
  Budget.guarded Madd.files (by decide +kernel)

theorem Modules.Poly.budgets : Budget.Guarded Verified.Examples.Poly.compiled.module
    Modules.Poly.obj Modules.Poly.exe :=
  Budget.guarded Modules.Poly.files (by decide +kernel)

theorem Modules.Calls.budgets : Budget.Guarded Verified.Examples.Calls.compiled.module
    Modules.Calls.obj Modules.Calls.exe :=
  Budget.guarded Modules.Calls.files (by decide +kernel)

theorem Modules.Select.budgets : Budget.Guarded Verified.Examples.Select.compiled.module
    Modules.Select.obj Modules.Select.exe :=
  Budget.guarded Modules.Select.files (by decide +kernel)

theorem CopyFile.budgets : Budget.Guarded Verified.Examples.WasiReadAll.command.module
    CopyFile.objectFile CopyFile.executable :=
  Budget.guarded CopyFile.files (by decide +kernel)

theorem SumFile.budgets : Budget.Guarded Demos.RunningSum.module
    SumFile.objectFile SumFile.executable :=
  Budget.guarded SumFile.files (by decide +kernel)

theorem SumFpFile.budgets : Budget.Guarded Demos.RunningSumFp.module
    SumFpFile.objectFile SumFpFile.executable :=
  Budget.guarded SumFpFile.files (by decide +kernel)

#print axioms Madd.budgets
#print axioms Modules.Poly.budgets
#print axioms Modules.Calls.budgets
#print axioms Modules.Select.budgets
#print axioms CopyFile.budgets
#print axioms SumFile.budgets
#print axioms SumFpFile.budgets

end LeanExe.X86
