# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check public proofs about externally produced Wasm files.  See make translation-check."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic_ns

HERE = Path("tests/translation")
ROOT = Path(".lake/build/lib/lean")
BASE = Path("build/optimized/O3")
OUT = Path("build/translation")
CASES = {"Reductions": "libwordreductions", "Folds": "folds", "Inline": "fold", "Combined": "fold"}
LEAN = ["lean", "-j1", "-s", "65536"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*cmd, **kwargs):
    start = monotonic_ns()
    subprocess.run(cmd, check=True, **kwargs)
    return (monotonic_ns() - start) / 1e9


def reject(reason, message, *cmd):
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode != 1 or not re.search(message, result.stdout, re.S):
        raise RuntimeError(f"{reason}: unexpected exit {result.returncode}\n{result.stdout}")
    print(f"Rejected {reason}", flush=True)


def execute(key, directory, work, lines):
    report = work / "cases.json"
    run("uv", "run", "tests/verified/cases.py", "--precompile", "--counters",
        "--wasm-dir", directory, "--report", report, input=lines)
    rows = json.loads(report.read_text())
    sha = digest(directory / f"{key}.wasm")
    if not rows or any(row.pop("sha256") != sha or row["module"] != key for row in rows):
        raise ValueError(f"missing or stale cases for {key}")
    return rows


def proof(work, name):
    return [*LEAN, "-R", ROOT, "-o", work / f"{name}.olean", work / f"{name}.lean"]


def verify(work, name, statements=None):
    times = {"proof": run(*proof(work, name))}
    obj = work / f"{name}.olean"
    before = digest(obj)
    mod = f"TestSupport.{work.name}.{name}"
    times["replay"] = run("uv", "run", "tests/verified/replay.py", "1", mod)
    times["axioms"] = run(*LEAN, "--run", "tests/verified/AllAxioms.lean", "--only", mod)
    if statements:
        times["statements"] = run(*statements)
    if digest(obj) != before:
        raise ValueError(f"{name}: proof object changed")
    return times


def audit(work, name, key, output):
    return [*LEAN, "--run", HERE / "Audit.lean", key, BASE / f"{key}.wasm", output,
            f"TestSupport.{work.name}.{name}"]


def negative(work, name, key, source, output):
    reject("wrong registered source", "wrong recipe or source",
           *audit(work, name, "folds", output))
    path = work / "output.wasm"
    data = output.read_bytes()
    for variant, why, old, new, term in (
        ("altered", "i64.or in place of i64.xor", bytes.fromhex("20 03 20 04 85"),
         bytes.fromhex("20 03 20 04 84"), "programInto"),
        ("renamed", "renamed export", b"productArray", b"ProductArray", "toList"),
    ):
        if data.count(old) != 1:
            raise ValueError(f"{why}: expected one occurrence")
        path.write_bytes(data.replace(old, new))
        run("wasm-tools", "validate", path)
        (work / f"{variant}.wasm").write_bytes(path.read_bytes())
        reject(why + " after checking", "proof differs at byte", *audit(work, name, key, path))
        (work / "Altered.lean").write_bytes(source.read_bytes())
        reject(why + " during proof", rf"error: Tactic `decide` .*?{term}",
               *proof(work, "Altered"))
    path.write_bytes(data)
    (work / "Rejection.lean").write_bytes((HERE / "Rejection.lean").read_bytes())
    verify(work, "Rejection")
    for why, old, new, diagnostic in (
        ("weakened statement", "theorem session :", "theorem session (_ : False) :",
         "Supplement.session changed the specification of Reuse.sessionFor"),
        ("missing proof", r"\bsession\b", "otherSession", "unknown declaration Supplement.session"),
    ):
        text = re.sub(old, new, source.read_text())
        (work / "Claim.lean").write_text(text)
        run(*proof(work, "Claim"))
        reject(why, diagnostic, *audit(work, "Claim", key, output))


def check(name, key):
    source = HERE / f"{name}.lean"
    output = HERE / f"{name}.wasm"
    original = Path(f"build/verified/{key}.wasm")
    base = BASE / f"{key}.wasm"
    inputs = (source, output, original, base)
    hashes = {str(path): digest(path) for path in inputs}
    if hashes[str(base)] == hashes[str(output)]:
        raise ValueError(f"{name}: unchanged output")
    print(f"{name}  {hashes[str(output)]}", flush=True)
    times = {"validate": run("wasm-tools", "validate", output)}
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Translation_") as tmp:
        work = Path(tmp)
        (work / f"{name}.lean").write_bytes(source.read_bytes())
        (work / "base.wasm").write_bytes(base.read_bytes())
        (work / "output.wasm").write_bytes(output.read_bytes())
        times.update(verify(work, name, audit(work, name, key, output)))
        if name == "Reductions":
            negative(work, name, key, source, output)
        with (OUT / "cases.txt").open("rb") as cases:
            lines = b"".join(line for line in cases if line.startswith(f"{key}|".encode()))
        (work / f"{key}.wasm").write_bytes(output.read_bytes())
        results = execute(key, work, work, lines)
        for folder in (original.parent, BASE):
            if results != execute(key, folder, work, lines):
                raise ValueError(f"{name}: cases or allocation counters differ from {folder}")
    if hashes != {str(path): digest(path) for path in inputs}:
        raise ValueError(f"{name}: input changed during checks")
    return dict(module=key, sha256=hashes, seconds=times, cases=results)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / "checked.json"
    target.unlink(missing_ok=True)
    records = {name: check(name, key) for name, key in CASES.items()}
    target.write_text(json.dumps(records, indent=2) + "\n")
    print(target)


if __name__ == "__main__":
    main()
