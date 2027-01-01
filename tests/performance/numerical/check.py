# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the two numerical exports against the original O3 file."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests").resolve()))
from translation.check import BASE, LEAN, ROOT, digest, run, verify

HERE = Path("tests/performance/numerical")
OUT = Path("build/performance/numerical")
FILES = {"reference": BASE / "gpt32.wasm", "shared": OUT / "gpt32.wasm"}
REUSE = {"reuse": OUT / "reuse.wasm"}


def check(files, output, source, target, proof, audit, report):
    OUT.mkdir(parents=True, exist_ok=True)
    report.unlink(missing_ok=True)
    run(*LEAN, "--run", "tools/Emit.lean", f"TestSupport.Numerical.{source}",
        f"Performance.Numerical.{target}", files[output])
    inputs = {"Files.lean": HERE / proof, **{f"{k}.wasm": f for k, f in files.items()}}
    hashes = {k: digest(f) for k, f in inputs.items()}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Numerical_") as tmp:
        work = Path(tmp)
        for k, f in inputs.items():
            (work / k).write_bytes(f.read_bytes())
        for k in files:
            run("wasm-tools", "validate", work / f"{k}.wasm")
        statements = [*LEAN, "--run", HERE / audit, f"TestSupport.{work.name}.Files",
                      *files.values()]
        seconds = verify(work, "Files", statements)
        for k, f in inputs.items():
            if digest(work / k) != hashes[k] or digest(f) != hashes[k]:
                raise ValueError(f"{k} changed during verification")
    report.write_text(json.dumps(dict(sha256=hashes, seconds=seconds), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["replace", "reuse"])
    if parser.parse_args().mode == "replace":
        check(FILES, "shared", "Replacement", "optimized", "Files.lean", "Audit.lean", OUT / "checked.json")
    else:
        check(REUSE, "reuse", "ReuseFiles", "Resident.optimized", "ReuseFiles.lean", "ReuseAudit.lean",
              OUT / "reuse.json")
