# /// script
# requires-python = ">=3.12"
# ///
"""Record the artifacts of a successful make check on a clean checkout. Run make verification-record."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import replay


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def revision():
    if output("git", "status", "--porcelain"):
        sys.exit("verification-record requires a clean checkout")
    return output("git", "rev-parse", "HEAD")


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def case_manifest(path):
    """Reconstruct the expected counts and input digests independently of the host runners."""
    entries, hashes = {}, {}
    with path.open() as file:
        for line in file:
            fields = line.rstrip("\n").split("|")
            key = tuple(fields[:2])
            if key not in hashes:
                hashes[key] = hashlib.sha256()
                entries[key] = dict(cases=0, allocations=0)
            hashes[key].update(("|".join(fields) + "\n").encode())
            entries[key]["cases"] += 1
            entries[key]["allocations"] += int(len(fields) >= 6 and bool(fields[5]))
    return {key: dict(row, casesSha256=hashes[key].hexdigest()) for key, row in entries.items()}


def check_results(suite, rows, manifest, artifacts):
    """Every case of every built module must have run against the recorded binary."""
    expected = {key: dict(counts, sha256=artifacts[key[0]])
                for key, counts in manifest.items() if key[0] in artifacts}
    if not expected:
        sys.exit(f"{suite}: no shared cases")
    for row in rows:
        key = (row["module"], row["export"])
        label = f"{suite}: {key[0]}.{key[1]}"
        entry = expected.pop(key, None)
        if entry is None:
            sys.exit(f"{label}: unexpected or duplicate result")
        for field, value in entry.items():
            if type(row.get(field)) is not type(value) or row[field] != value:
                sys.exit(f"{label}: {field} mismatch")
    if expected:
        module, fn = next(iter(expected))
        sys.exit(f"{suite}: missing result for {module}.{fn}")


def native_outcomes(suite, registered):
    outcomes = {}
    aligned = suite.name == "aligned-verified"
    required = set(Path("tests/native/aligned-modules.txt").read_text().split()) if aligned else registered
    if not required <= registered:
        sys.exit(f"{suite}: unknown aligned modules {sorted(required - registered)}")
    for line in (suite / "outcomes.tsv").read_text().splitlines():
        name, status, code, sha = line.split("\t")
        if name not in registered or name in outcomes:
            sys.exit(f"{suite}: unexpected module {name}")
        if name in required and status == "built" and code == "0":
            if digest(suite / name) != sha:
                sys.exit(f"{suite}: executable changed for {name}")
            outcomes[name] = dict(status=status, sha256=sha,
                                  exports=(suite / (name + ".exports")).read_text().splitlines())
        elif (name not in required and status == "skipped-no-alignment-proof"
              and code == "4" and sha == "-"):
            if (suite / name).exists() or (suite / (name + ".exports")).exists():
                sys.exit(f"{suite}: stale output for skipped module {name}")
            outcomes[name] = dict(status=status, exit=4)
        else:
            sys.exit(f"{suite}: unexpected outcome for {name}")
    if set(outcomes) != registered:
        sys.exit(f"{suite}: incomplete native report")
    return outcomes


def make(*args):
    """Start a fresh Make invocation. Inherited command-line variables override the Makefile."""
    env = os.environ.copy()
    for key in ("MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "MAKEFILES", "MAKE"):
        env.pop(key, None)
    subprocess.run(["make", *args], env=env, check=True)


def full_replay(workers=1):
    """Replay the checked build separately. A focused invocation cannot supply this report."""
    replay.REPORT.unlink(missing_ok=True)
    make("replay-modules", "REPLAY_MODULES=", f"WORKERS={workers}")
    report = json.loads(replay.REPORT.read_text())
    if report["modules"] != list(replay.modules()):
        sys.exit("kernel replay does not match the complete checked build")
    return report


def full_check(workers):
    for suite in ("verified", "native/verified", "native/aligned-verified"):
        (Path("build") / suite / "results.json").unlink(missing_ok=True)
    for report in ("float-words", "float-bits", "burgers-benchmark"):
        Path(f"build/verified/{report}.json").unlink(missing_ok=True)
    make(f"-j{workers}", "check")
    make("checked-imports")


def main():
    directory = Path("build/verified")
    target = directory / "verification.json"
    target.unlink(missing_ok=True)
    source = revision()
    workers = int(os.environ.get("WORKERS", "1"))
    if workers < 1:
        sys.exit("WORKERS must be positive")
    full_check(workers)
    kernel_replay = full_replay(workers)
    registry = Path("tests/verified")
    checked = dict()
    for line in (registry / "numerics.txt").read_text().splitlines():
        name, theorem, file = line.split(":")
        if name in checked:
            sys.exit(f"duplicate file proof for {name}")
        checked[name] = dict(theoremModule=theorem, fileProof=file)
    wasm = {}
    rows = []
    for line in (registry / "modules.txt").read_text().splitlines():
        _, constant, name = line.split(":")
        if name in wasm:
            sys.exit(f"duplicate module {name}")
        path = directory / (name + ".wasm")
        wasm[name] = digest(path)
        rows.append(dict(name=name, path=str(path), sha256=wasm[name], module=constant, proof=checked.get(name)))
    registered = set(wasm)
    if registered - set(checked) != {"byhand"} or set(checked) - registered:
        sys.exit("file-proof registry changed, review the byhand exception")
    results, native = {}, {}
    manifest = case_manifest(directory / "cases.txt")
    delegated = {line.split()[0] for line in (registry / "no-cases.txt").read_text().splitlines()}
    if {m for m, _ in manifest} | delegated != registered:
        sys.exit("shared cases and separate suites do not match the module registry")
    for suite in [directory, Path("build/native/verified"), Path("build/native/aligned-verified")]:
        results[str(suite)] = json.loads((suite / "results.json").read_text())
        artifacts = wasm
        if suite != directory:
            native[str(suite)] = native_outcomes(suite, registered)
            artifacts = {m: row["sha256"] for m, row in native[str(suite)].items() if row["status"] == "built"}
        check_results(suite, results[str(suite)], manifest, artifacts)
    # Regenerate the inventory against the binaries and execution reports just checked.
    subprocess.run(["node", "tests/verified/coverage.mjs"], check=True)
    record = dict(revision=source, lean=output("lake", "env", "lean", "--version"),
                  mode="checked", command="make check", kernelReplay=kernel_replay,
                  wasm=rows, sharedCases=results, native=native,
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
