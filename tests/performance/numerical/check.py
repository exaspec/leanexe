# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the two numerical exports against the original O3 file."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests").resolve()))
from translation.check import BASE, LEAN, ROOT, digest, run, verify

HERE = Path("tests/performance/numerical")
OUT = Path("build/performance/numerical")
FILES = {"reference": BASE / "gpt32.wasm", "shared": OUT / "gpt32.wasm"}


def check():
    OUT.mkdir(parents=True, exist_ok=True)
    report = OUT / "checked.json"
    report.unlink(missing_ok=True)
    run(*LEAN, "--run", "tools/Emit.lean", "TestSupport.Numerical.Replacement",
        "Performance.Numerical.optimized", FILES["shared"])
    inputs = {"Files.lean": HERE / "Files.lean", **{f"{k}.wasm": f for k, f in FILES.items()}}
    hashes = {k: digest(f) for k, f in inputs.items()}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Numerical_") as tmp:
        work = Path(tmp)
        for k, f in inputs.items():
            (work / k).write_bytes(f.read_bytes())
        for k in FILES:
            run("wasm-tools", "validate", work / f"{k}.wasm")
        audit = [*LEAN, "--run", HERE / "Audit.lean", f"TestSupport.{work.name}.Files",
                 *FILES.values()]
        seconds = verify(work, "Files", audit)
        for k, f in inputs.items():
            if digest(work / k) != hashes[k] or digest(f) != hashes[k]:
                raise ValueError(f"{k} changed during verification")
    report.write_text(json.dumps(dict(sha256=hashes, seconds=seconds), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    check()
