# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Run the registered applications, matrix shapes, and oversized calls in Wasmtime."""

import json
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check import FILES, HERE, OUT, REUSE, digest
from translation.check import execute


CALLS = OUT.parent / "calls"


def checked():
    records = {}
    for name, files, source in [("checked", FILES, "Files.lean"), ("reuse", REUSE, "ReuseFiles.lean")]:
        proof = json.loads((OUT / f"{name}.json").read_text())
        records[name] = proof
        sources = {f"{k}.wasm": p for k, p in files.items()} | {"Files.lean": HERE / source}
        if {k: digest(path) for k, path in sources.items()} != proof["sha256"]:
            raise ValueError(f"{name} inputs changed after the proof")
    return records


def words(path, text):
    data = [int(w) for w in text.split(",")] if text else []
    path.write_bytes(struct.pack(f"<{len(data)}Q", *data))
    return path


def inputs(line, work):
    mod, entry, kind, raw, answer = line.split("|")
    if mod != "gpt32" or kind != "array-u64" or not (answer.startswith("[") and answer.endswith("]")):
        raise ValueError(f"unexpected array case for {mod}.{entry}")
    x, y, b, width, scalar = raw.split()
    paths = []
    for name, value in zip("xyb", [x, y, b]):
        tag, data = value.split(":")
        if tag == "array-u64":
            paths.append(words(work / name, data))
        elif tag == "file-u64":
            paths.append(Path(data))
        else:
            raise ValueError(f"unknown array argument {tag}")
    tag = {"linear32": "i64:", "layerNorm32": "f32:"}[entry]
    return [int(width.removeprefix("i64:")), int(scalar.removeprefix(tag)), *paths,
            words(work / "answer", answer[1:-1])]


def reuse_cases():
    edges = (OUT / "edge.txt").read_text().splitlines()
    large = (OUT.parent / "cases.txt").read_text().splitlines()
    samples = [line for line in edges + large if line.startswith("gpt32|") and not line.endswith("|trap")]
    count, records = 3, []
    with TemporaryDirectory(dir=OUT) as tmp:
        for line in samples:
            entry = line.split("|")[1]
            args = list(map(str, inputs(line, Path(tmp))))
            for mode, path in [("resident", FILES["shared"]), ("reuse", REUSE["reuse"])]:
                data = subprocess.check_output([CALLS, path, mode, entry, str(count), *args], text=True)
                tag, calls, _, _, _, _, _, allocs, frees, size = data.split()
                if tag != "calls" or int(calls) != count:
                    raise ValueError(f"unexpected call report {data}")
                records.append(dict(mode=mode, entry=entry, calls=int(calls) + 1, allocations=int(allocs),
                                    frees=int(frees), memory_bytes=int(size)))
    (OUT / "retained.json").write_text(json.dumps(records, indent=2) + "\n")
    print(f"Matched {len(samples)} input sets and {(count + 1) * len(samples)} calls per buffer mode")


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
    reuse_cases()
    if checked() != proof:
        raise ValueError("proof changed during the test")
    (OUT / "cases.json").write_text(json.dumps(a, indent=2) + "\n")
    print(f"Matched {len(lines)} calls per file across all {len(a)} exports")


if __name__ == "__main__":
    cases()
