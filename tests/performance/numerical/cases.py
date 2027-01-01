# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Run the registered applications, matrix shapes, and oversized calls in Wasmtime."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check import FILES, HERE, OUT, digest
from translation.check import execute


def checked():
    proof = json.loads((OUT / "checked.json").read_text())
    for key, path in {**{f"{k}.wasm": p for k, p in FILES.items()}, "Files.lean": HERE / "Files.lean"}.items():
        if digest(path) != proof["sha256"][key]:
            raise ValueError(f"{path} changed after the proof")
    return proof


def cases():
    proof = checked()
    registered = Path("build/verified/cases-gpt32.txt")
    lines = [line for line in registered.read_bytes().splitlines(True) if line.startswith(b"gpt32|")]
    if len({line.split(b"|")[1] for line in lines}) != 13:
        raise ValueError("missing registered gpt32 exports")
    lines.extend((OUT / "edge.txt").read_bytes().splitlines(True))
    lines.extend(line for line in Path("build/performance/cases.txt").read_bytes().splitlines(True)
                 if line.startswith(b"gpt32|"))
    with TemporaryDirectory(dir=OUT) as tmp:
        a, b = [execute("gpt32", f.parent, Path(tmp), b"".join(lines)) for f in FILES.values()]
    if a != b or sum(r["cases"] for r in a) != len(lines):
        raise ValueError("input coverage, results, or allocation counts differ")
    if checked() != proof:
        raise ValueError("proof changed during the test")
    (OUT / "cases.json").write_text(json.dumps(a, indent=2) + "\n")
    print(f"Matched {len(lines)} calls per file across all {len(a)} exports")


if __name__ == "__main__":
    cases()
