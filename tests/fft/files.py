# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the three FFT files, including warm-up and timed calls, before measuring them."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests").resolve()))
from translation.check import BASE, LEAN, ROOT, RUNTIME, digest, verify

OUT = Path("build/fft")
FILES = {"canonical": Path("build/verified/fft.wasm"), "o3": BASE / "fft.wasm",
         "runtime": RUNTIME / "fft.wasm"}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    report = OUT / "checked.json"
    report.unlink(missing_ok=True)
    proof = Path("tests/fft/Files.lean")
    inputs = {"Files.lean": proof, **{f"{key}.wasm": path for key, path in FILES.items()}}
    hashes = {name: digest(path) for name, path in inputs.items()}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Fft_") as tmp:
        work = Path(tmp)
        for name, path in inputs.items():
            (work / name).write_bytes(path.read_bytes())
        audit = [*LEAN, "--run", "tests/fft/Audit.lean", f"TestSupport.{work.name}.Files",
                 FILES["canonical"], FILES["o3"], FILES["runtime"]]
        seconds = verify(work, "Files", audit)
        for name, path in inputs.items():
            if digest(work / name) != hashes[name] or digest(path) != hashes[name]:
                raise ValueError(f"{name} changed during verification")
    report.write_text(json.dumps(dict(sha256=hashes, seconds=seconds), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    main()
