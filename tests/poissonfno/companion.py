# /// script
# requires-python = ">=3.12"
# ///
"""Convert the export of the companion code's 1D Poisson solution model to the input of fno.

The export directory holds config.json, weights.json, and predictions.json, which the companion's
export script writes from the checkpoint models/poisson_1d/solution.pt (weights as the exact
binary64 values of the stored float32 numbers, written with float.hex).  The model is
neuraloperator 2.0.0's FNO with one Fourier block: a lifting channel MLP 1 -> 8 -> 4 with tanh
between its two layers, the block conv(z) + skip(z) without an activation after it (FNOBlocks
applies the activation only between blocks), and a projection channel MLP 4 -> 8 -> 1 with tanh
between its layers.  As layers of fno: affine 1 -> 8, tanh, affine 8 -> 4, Fourier 4 -> 4 with
K = 16, affine 4 -> 8, tanh, affine 8 -> 1.  A Conv1d weight of shape [out, in, 1] is W by rows.  The
Fourier layer's W is the skip weight [out, in, 1], its b the spectral bias [out, 1], and its
multiplier R_cc'k, from input channel c' to output channel c at mode k, is weight[c', c, k] of the
stored half spectrum [in, out, 17] for k >= 0 and its conjugate for k < 0: the spectral layer
computes rfft with norm "forward", contracts "bik,iok->bok", sets bin 0 to its real part, and
applies irfft with norm "forward", which is Re sum_|k|<=16 R_k zhat_k e^(2 pi i k x) with
zhat_k = (1/L) int z e^(-2 pi i k x / L) in the continuum.
Usage: uv run tests/poissonfno/companion.py EXPORT-DIR LICENSE OUT.json, with the companion
repository's LICENSE, whose text the output carries."""
import json
import sys
from pathlib import Path


def values(rec):
    return [float.fromhex(v) for v in rec["values"]]


def main() -> int:
    src, lic, dst = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    config = json.loads((src / "config.json").read_text())
    w = json.loads((src / "weights.json").read_text())
    preds = json.loads((src / "predictions.json").read_text())
    mc = config["model_config"]
    if (mc["n_layers"], mc["in_channels"], mc["out_channels"], mc["non_linearity"],
            mc["use_channel_mlp"], mc["positional_embedding"], mc["fno_skip"]) != \
            (1, 1, 1, "tanh", False, None, "linear"):
        raise SystemExit(f"unsupported model configuration: {mc}")
    params: list[float] = []
    params += values(w["lifting.fcs.0.weight"]) + values(w["lifting.fcs.0.bias"])
    params += values(w["lifting.fcs.1.weight"]) + values(w["lifting.fcs.1.bias"])
    spec = w["fno_blocks.convs.0.weight.tensor"]
    cin, cout, half = spec["shape"]
    K = half - 1
    re = [float.fromhex(v) for v in spec["real"]]
    im = [float.fromhex(v) for v in spec["imag"]]
    skip = values(w["fno_blocks.fno_skips.0.conv.weight"])
    bias = values(w["fno_blocks.convs.0.bias"])
    m = 2 * K + 1
    R_re, R_im = [0.0] * (cout * cin * m), [0.0] * (cout * cin * m)
    for c in range(cout):
        for j in range(cin):
            for k in range(-K, K + 1):
                a = (j * cout + c) * half + abs(k)
                idx = (c * cin + j) * m + k + K
                R_re[idx] = re[a]
                R_im[idx] = im[a] if k >= 0 else -im[a]
    params += skip + bias + R_re + R_im
    params += values(w["projection.fcs.0.weight"]) + values(w["projection.fcs.0.bias"])
    params += values(w["projection.fcs.1.weight"]) + values(w["projection.fcs.1.bias"])
    hidden, lift, proj = mc["hidden_channels"], 2 * mc["hidden_channels"], 2 * mc["hidden_channels"]
    out = {
        "source": "Exported from the paper's companion repository, commit 37e934e, checkpoint "
                  f"{config['checkpoint']}, SHA-256 {config['checkpoint_sha256']}, with torch "
                  "2.9.1 and neuraloperator 2.0.0; converted by tests/poissonfno/companion.py.",
        "license": lic.read_text(),
        "model_config": mc,
        "metrics": config.get("metrics"),
        "kinds": [0, 1, 0, 2, 0, 1, 0],
        "widths": [1, lift, lift, hidden, hidden, proj, proj, 1],
        "modes": [0, 0, 0, K, 0, 0, 0],
        "params": [p.hex() for p in params],
        "forcing": preds["forcing"],
        "grid": preds["grid"],
        "runs": [{"n": r["n"], "y_native": r["y_native"], "y_float64": r["y_float64"],
                  "seconds_native": r["seconds_native"], "seconds_float64": r["seconds_float64"]}
                 for r in preds["runs"]],
    }
    dst.write_text(json.dumps(out, indent=0) + "\n")
    print(f"{len(params)} parameters, K = {K}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
