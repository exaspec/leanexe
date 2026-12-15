# Check one large RV32 function in pieces

Use this when the first function alone exceeds memory in the kernel's
image comparison. Run the file check with one Lean worker and
`set_option Elab.async false`. A diagnostic with `-M7600 -Dprofiler=true`
identified the integer step while the other sections finished. Discard
the whole failed check, including any later reports that rely on a failed
decision.

Prove the frame fields with `TestSupport.RV32.StepParts.frame_eq` and the
body size separately. Rewrite both inside `LeanExe.RV32.genFunction` before
each closed decision. Taking a short prefix alone still generates the whole
function. Check the computed words with `TestSupport.RV32.StepParts.piece`
at successive instruction offsets and use `TestSupport.RV32.StepParts.suffix`
for the entire remainder. Give each piece its own declaration. This trades
more evaluations of the generator for a smaller peak during encoding.

Join from the right with `TestSupport.RV32.StepParts.join`, giving the
start, length and remaining instruction count explicitly. Inferring all
three under the expected total reached the recursion limit. The theorem
requires the next offset to be the current offset plus the current length,
and relates those instruction counts to byte offsets. Close the comparison
with `TestSupport.RV32.StepParts.finish` and use
`TestSupport.RV32.StepParts.step` to supply the layout and size checks.

In `tests/TestSupport/RV32/IntFile.lean`, see
`TestSupport.RV32.IntFile.Step.checked` for all 14,141 instructions and
`TestSupport.RV32.IntFile.int_step` for the first function of the program.

Check the last pieces as well as the first when choosing lengths. Later
decisions must drop more instructions before comparing bytes. In the
sliding-window step, four pieces of nearly equal length produced increasing
memory peaks. Splitting subsequent groups of callees left those peaks
unchanged. See `TestSupport.RV32.PumpWinFile.Step.checked` for a partition
with shorter pieces toward the end. Keep the last comparison on the whole
suffix, so a longer generated function still fails.
