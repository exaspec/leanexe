# Reviews of the layer functional's statements

Two agents that did not write the statements reviewed them against [the request](request.txt): one reviewed the design's statements before any proof, and one reviewed the final statements with every proof removed.  Each wrote its own reading of the request first, checked the conjectured coefficients by its own computation, and named wrong programs that the statements would accept.  Both found every sign and constant of the composed coefficients correct.

## Design review

| Finding | Disposition |
|---|---|
| The first slack's absolute term, `2^-1050 (1 + X + T)`, was a sum of magnitudes, but the library's outward step of an exact zero, `±2^-1074`, is multiplied by the offset and the coefficients: `zlo = zhi = 2^30`, `w = 1`, `r = -1`, `p = 1` violates it. | The floor is `scale/2^1050`.  A scratch model found a second failure of an intermediate correction, at `p = -q₀ = 1.9·10^90`, which the final floor covers.  `tests/fourierfunctional/check.py` keeps the first input and requires the first expression to fail there. |
| A range of `2^256` on each word left larger valid inputs unconstrained, with status 1 meaning only "not certified". | Acceptance and the slack hold for `scale ≤ 2^880`, which covers `zlo = zhi = 2^300` with small coefficients, and `LayerSpec` states that status 1 implies `scale > 2^880`. |
| The ends were unconstrained on failure. | `LayerSpec` states zero words for every nonzero status. |
| `ContainsIdeal` fixes the request's method and rejects sharper programs. | Kept as a named property of this method, at the request's direction, beside the inclusion `EnclosesAll`. |
| "A direct enclosure is wide" held only by reading `directBound`'s code. | `mode_independent_wide` bounds the width of every two-stage enclosure from below, without a program, and `directBound_sound` makes the direct result a valid enclosure. |
| The first kernel case left `b`, `r`, `c`, `p`, and `D` at zero. | `mixInput` adds them. |

## Review of the final statements

| Finding | Disposition |
|---|---|
| The status-1 clause names the program's `core`, which a master statement usually avoids. | Kept: the request asks to distinguish arithmetic failure in this calculation from invalid input and allows the step conditions in the call's result.  The clause `status 1 → scale > 2^880` states the program-independent part. |
| `fourierfunctional_interface` omitted the initial values of the globals and the program's tables, and no statement said that the module's first store is ready. | The interface states the globals' initial values and mutability and `compiled.tables = []`, and `fourierfunctional_initial` states that the initial store is ready. |
| `fourierfunctional_binary` stated validity and the export list for some module that the bytes encode, which equals `compiled.module` only through the decoder's determinism. | It states `Wasm.Encoding.Encodes`, validity, and the export list of `compiled.module` itself. |
| The kernel cases have all composed coefficients zero and `p + q₀ = 0`, so a sign error in `c q₂` of `q₁'`, `w - r` in the center, or a factor of 2 in the radius leaves their words unchanged. | `LayerSpec` excludes these errors for every input, and the exact check's inputs detect them; `generic_check` adds a kernel case with every word nonzero and a positive radius, and the docstring of `mixInput` no longer claims that it exercises every term. |
| No kernel case reaches status 1 or status 3. | `overflow_status`, `nan_status`, and `reversed_status`. |
| No statement related the two methods' radii. | `radius_compose_le` states that the composed radius is at most the direct radius for `ℓ ≤ h`. |
| Outside the range, the master statement accepts any finite interval that contains the ideal interval, such as `[-MAX, MAX]`. | Kept: the request asks for acceptance and the slack on a stated range; the call statements fix the words for every input, and the README states the limitation. |
| The header of `Master.lean` said that `fourierfunctional_binary` joins the interface. | The header states what each theorem joins. |
| The extracted statements of `layerFunctional_export` were cut at the `:=` of its record, and the generated file theorems were not in the extract. | An artifact of the extraction; `layerFunctional_export` states the export at function 31, and `file_theorems` writes `fourierfunctional_file` and `fourierfunctional_file_decode`. |

The reviewer's model of the program reproduced the kernel's words on both kernel cases, and its estimate of the smallest width of the relaxed problem of the first case, about 2,600, exceeds the 650 that `mode_independent_wide` proves; no statement claims more than 650.
