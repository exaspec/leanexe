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

HERE = Path("tests/fft")
SIMD = {"paired": OUT / "paired.wasm", "scalar": OUT / "scalar.wasm", "o3": FILES["o3"]}
GROUPS = {"Simd": SIMD}


def hashes(group):
    return {name: digest(path) for name, path in GROUPS[group].items()}


def checked(group):
    report = json.loads((OUT / f"{group}.json").read_text())
    actual = hashes(group)
    if actual != report["files"]:
        raise ValueError(f"{group}: a checked file changed")
    return actual


def check(group):
    files = GROUPS[group]
    report = OUT / f"{group}.json"
    report.unlink(missing_ok=True)
    name = group + "Files"
    source = HERE / f"{name}.lean"
    audit = HERE / f"{group}Audit.lean"
    before = hashes(group)
    inputs = {source.name: source, **{f"{k}.wasm": v for k, v in files.items()}}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix=f"Fft_{group}_") as tmp:
        work = Path(tmp)
        for key, path in inputs.items():
            (work / key).write_bytes(path.read_bytes())
        cmd = [*LEAN, "--run", audit, f"TestSupport.{work.name}.{name}", *files.values()]
        seconds = verify(work, name, cmd)
        if before != hashes(group) or any(digest(work / k) != digest(v) for k, v in inputs.items()):
            raise ValueError(f"{group}: an input changed during verification")
    report.write_text(json.dumps(dict(files=before, seconds=seconds), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    check(parser.parse_args().group)
