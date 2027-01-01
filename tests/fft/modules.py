# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Prove, replay, and audit optional FFT files from a snapshot of their inputs."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from files import FILES, LEAN, OUT, ROOT, digest, verify
from translation.check import run

HERE = Path("tests/fft")
SIMD = {"paired": OUT / "paired.wasm", "scalar": OUT / "scalar.wasm", "o3": FILES["o3"]}
PROGRAMS = {"Plans": ("Compiled", "compiled"),
            "Real": ("Packed", "packed"),
            "Rectangle": ("Axes", "axes"),
            "General": ("Dual", "dual")}
GROUPS = {k: {k.lower(): OUT / f"{k.lower()}.wasm"} for k in PROGRAMS}
GROUPS["Simd"] = SIMD
GROUPS["Single"] = {k: OUT / f"{k}.wasm" for k in ("single", "single-scalar")}
GROUPS["Radix"] = {"ptx": OUT / "radix.ptx", "gather": OUT / "gather.ptx"}
GROUPS["Transpose"] = {"wgsl": OUT / "move.wgsl", "ptx": OUT / "move.ptx"}


def hashes(group):
    return {name: digest(path) for name, path in GROUPS[group].items()}


def checked(group):
    report = json.loads((OUT / f"{group}.json").read_text())
    actual = hashes(group)
    if actual != report["files"]:
        raise ValueError(f"{group}: a checked file changed")
    return actual


def emit(group, path):
    module, program = PROGRAMS[group]
    with TemporaryDirectory(dir=OUT) as tmp:
        original = Path(tmp) / "original.wasm"
        source = f"Library.Numerics.Fourier.Fft.Extended.{program}.module"
        run(*LEAN, "--run", "tools/Emit.lean", f"TestSupport.FftExtended.{module}", source, original)
        run("wasm-tools", "validate", original)
        optimized = Path(tmp) / path.name
        run(*LEAN, "--run", "tools/Optimize.lean", "-O3", original, optimized)
        run("wasm-tools", "validate", optimized)
        optimized.replace(path)


def check(group):
    OUT.mkdir(parents=True, exist_ok=True)
    files = GROUPS[group]
    report = OUT / f"{group}.json"
    report.unlink(missing_ok=True)
    name = group + "Files"
    source = HERE / f"{name}.lean"
    if group in {"Simd", "Single"}:
        audit, params = "SimdAudit.lean", []
    elif group in {"Transpose", "Radix"}:
        audit, params = f"{group}Audit.lean", []
    else:
        emit(group, files[group.lower()])
        audit, params = "ExtendedAudit.lean", [group]
    before = hashes(group)
    inputs = {source.name: source, **{(v.name if v.suffix != ".wasm" else f"{k}.wasm"): v
                                      for k, v in files.items()}}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix=f"Fft_{group}_") as tmp:
        work = Path(tmp)
        for key, path in inputs.items():
            (work / key).write_bytes(path.read_bytes())
        cmd = [*LEAN, "--run", HERE / audit, f"TestSupport.{work.name}.{name}", *params, *files.values()]
        seconds = verify(work, name, cmd)
        if before != hashes(group) or any(digest(work / k) != digest(v) for k, v in inputs.items()):
            raise ValueError(f"{group}: an input changed during verification")
    report.write_text(json.dumps(dict(files=before, seconds=seconds), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    check(parser.parse_args().group)
