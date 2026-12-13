# /// script
# requires-python = ">=3.12"
# ///
"""Record the artifacts of a successful make check on a clean checkout. Run make verification-record."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def revision():
    if output("git", "status", "--porcelain"):
        sys.exit("verification-record requires a clean checkout")
    return output("git", "rev-parse", "HEAD")


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def main():
    directory = Path("build/verified")
    target = directory / "verification.json"
    target.unlink(missing_ok=True)
    source = revision()
    subprocess.run(["make", "check"], check=True)
    subprocess.run(["make", "checked-imports"], check=True)
    registry = Path("tests/verified")
    checked = dict()
    for line in (registry / "numerics.txt").read_text().splitlines():
        name, theorem, file = line.split(":")
        checked[name] = dict(theoremModule=theorem, fileProof=file)
    rows = []
    for line in (registry / "modules.txt").read_text().splitlines():
        _, constant, name = line.split(":")
        path = directory / (name + ".wasm")
        rows.append(dict(path=str(path), sha256=digest(path), module=constant, proof=checked.get(name)))
    results = {}
    for suite in [directory, Path("build/native/verified"), Path("build/native/aligned-verified")]:
        results[str(suite)] = json.loads((suite / "results.json").read_text())
    record = dict(revision=source, lean=output("lake", "env", "lean", "--version"),
                  mode="checked", command="make check", wasm=rows, sharedCases=results,
                  coverage=json.loads((directory / "coverage.json").read_text()))
    if revision() != source:
        sys.exit("revision changed during verification")
    temporary = target.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, indent=2) + "\n")
    temporary.replace(target)
    print(f"{target}: {len(rows)} modules at {source}")


if __name__ == "__main__":
    main()
