# Checking dependencies before moving a WASM entry

When moving a function to a different module, check which arguments change in the execution equality. `Wasm.EntryUniform` varies the store within a fixed module. For an unchanged instruction sequence in a new module, the needed equality varies the module and keeps the initial store, locals and fuel fixed.

For a loop, use `Wasm.execOne_loop_succ` on both executions. A branch to label zero restarts at smaller fuel with the state and adjusted stack from the branch. Induct on fuel before introducing the store and locals. The proof of `Wasm.OneUniform.loop` shows the cases, and `Wasm.OneNoReturnCall.loop` carries the exclusion of tail dispatch through restarts.

The result of `Wasm.exec` can request a tail call. The surrounding `Wasm.run` resolves that request with the current module. See `Wasm.EntryUniform.of_code` for the use of `Wasm.CodeNoReturnCall` in this case. Even with this exclusion, an ordinary call may consult another declaration. The lemmas `Wasm.OneUniform.call` and `Wasm.OneNoReturnCall.call` both allow ordinary calls. When deleting the callee, either prove a separate simulation of that call or reject the entry, checking both arms of each conditional.
