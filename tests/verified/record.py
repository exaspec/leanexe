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


def native_outcomes(suite, registered):
    outcomes = {}
    for line in (suite / "outcomes.tsv").read_text().splitlines():
        name, status, code, sha = line.split("\t")
        if name not in registered or name in outcomes:
            sys.exit(f"{suite}: unexpected module {name}")
        if status == "built" and code == "0":
            if digest(suite / name) != sha:
                sys.exit(f"{suite}: executable changed for {name}")
            outcomes[name] = dict(status=status, sha256=sha,
                                  exports=(suite / (name + ".exports")).read_text().splitlines())
        elif (suite.name == "aligned-verified" and status == "skipped-no-alignment-proof"
              and code == "4" and sha == "-"):
            outcomes[name] = dict(status=status, exit=4)
        else:
            sys.exit(f"{suite}: unexpected outcome for {name}")
    if set(outcomes) != registered:
        sys.exit(f"{suite}: incomplete native report")
    return outcomes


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
    registered = set()
    rows = []
    for line in (registry / "modules.txt").read_text().splitlines():
        _, constant, name = line.split(":")
        registered.add(name)
        path = directory / (name + ".wasm")
        rows.append(dict(path=str(path), sha256=digest(path), module=constant, proof=checked.get(name)))
    if registered - set(checked) != {"byhand"} or set(checked) - registered:
        sys.exit("file-proof registry changed, review the byhand exception")
    results, native = {}, {}
    for suite in [directory, Path("build/native/verified"), Path("build/native/aligned-verified")]:
        results[str(suite)] = json.loads((suite / "results.json").read_text())
        if suite != directory:
            native[str(suite)] = native_outcomes(suite, registered)
    record = dict(revision=source, lean=output("lake", "env", "lean", "--version"),
                  mode="checked", command="make check", wasm=rows, sharedCases=results, native=native,
                  floatWords=json.loads((directory / "float-words.json").read_text()),
                  floatBits=json.loads((directory / "float-bits.json").read_text()),
                  burgersBenchmark=json.loads((directory / "burgers-benchmark.json").read_text()),
                  coverage=json.loads((directory / "coverage.json").read_text()))
    if revision() != source:
        sys.exit("revision changed during verification")
    temporary = target.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, indent=2) + "\n")
    temporary.replace(target)
    print(f"{target}: {len(rows)} modules at {source}")


if __name__ == "__main__":
    main()
