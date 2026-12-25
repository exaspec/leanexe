# /// script
# requires-python = ">=3.12"
# ///
"""Check one opt-check run, or compare all five runs and write the per-module CSV."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
import sys

from record import case_manifest, check_results, digest

root = Path("build/optimized")
original = Path("build/verified")
levels = ("O0", "O1", "O2", "O3", "Os")
universal = {"file", "equivalent", "implements"}


def file_info(path):
    return dict(bytes=path.stat().st_size, sha256=digest(path))


def separate(path, sha256):
    wasm, inputs, *lines = path.read_text().splitlines()
    if wasm != sha256 or not re.fullmatch("[0-9a-f]{64}", inputs) or not lines:
        sys.exit(f"{path}: stale or incomplete counters")
    totals = Counter()
    names = set()
    for line in lines:
        name, allocs, frees = line.split()
        if not allocs.isdecimal() or not frees.isdecimal():
            sys.exit(f"{path}: invalid counters on {line}")
        names.add(name)
        totals.update(cases=1, allocations=int(allocs), frees=int(frees))
    if path.suffix == ".sessions":
        expected = set(map(str, Path("tests/gpt/sessions").glob("*.txt")))
        if names != expected or len(lines) != len(expected):
            sys.exit(f"{path}: incomplete GPT sessions")
    return names, totals, (inputs, lines)


def check_level(level, registry, delegated, manifest):
    directory = root / level
    report = json.loads((directory / "report.json").read_text())
    if [row["name"] for row in report] != list(registry):
        sys.exit(f"{level}: report does not match the registry")
    artifacts = {name: file_info(directory / f"{name}.wasm") for name in registry}
    runs = json.loads((directory / "results.json").read_text())
    check_results(level, runs, manifest, {name: info["sha256"] for name, info in artifacts.items()})
    by_module = defaultdict(list)
    for run in runs:
        del run["sha256"]
        by_module[run["module"]].append(run)
    if set(by_module) | delegated != registry.keys():
        sys.exit(f"{level}: shared and separate cases do not cover the registry")
    for row in report:
        name = row["name"]
        mod, source, before = registry[name]
        after = artifacts[name]
        audit = json.loads((directory / f"{name}.proofs.json").read_text())
        proofs = audit.pop("proofs")
        if (row != audit or row["level"] != level or (row["mod"], row["source"]) != (mod, source)
                or row["before"] != before or row["after"] != after):
            sys.exit(f"{level} {name}: emission, audit and files disagree")
        if level == "O0" and before != after:
            sys.exit(f"{name}: O0 changed the canonical file")
        if proofs != sorted(set(proofs)) or not universal.issubset(proofs):
            sys.exit(f"{level} {name}: missing or duplicate proof")
        counts = Counter()
        for proof in set(proofs) - universal:
            counts[proof.rsplit(".", 1)[1] if "." in proof else "other_named"] += 1
        sha = after["sha256"]
        shared = by_module[name]
        exports = {run["export"] for run in shared}
        for run in shared:
            if not re.fullmatch("[0-9a-f]{64}", run["countersSha256"]):
                sys.exit(f"{level} {name}: missing counter digest")
            counts.update(cases=run["cases"], traps=run["traps"], allocation_checks=run["allocations"],
                          allocations=run["allocCount"], frees=run["freeCount"])
        calls = sessions = None
        if name in delegated:
            names, cases, calls = separate(directory / f"{name}.stats", sha)
            exports.update(names)
            counts.update(cases)
            if name == "gpt":
                _, stats, sessions = separate(directory / "gpt.sessions", sha)
                counts.update(sessions=stats["cases"], session_allocations=stats["allocations"],
                              session_frees=stats["frees"])
        counts["exports"] = len(exports)
        yield name, after["bytes"], row["recipe"], counts, (proofs, shared, calls, sessions)


def main():
    registry = {}
    for line in Path("tests/verified/modules.txt").read_text().splitlines():
        mod, source, name = line.split(":")
        registry[name] = mod, source, file_info(original / f"{name}.wasm")
    delegated = {line.split()[0] for line in Path("tests/verified/no-cases.txt").read_text().splitlines()}
    manifest = case_manifest(original / "cases.txt")
    output = root / "corpus.csv"
    selected = sys.argv[1:]
    if selected and (len(selected) != 1 or selected[0] not in levels):
        sys.exit("expected a single optimization level or no arguments")
    if not selected:
        output.unlink(missing_ok=True)
    baseline = {}
    fields = ("implements", "trapFree", "pure", "other_named", "exports", "cases", "traps",
              "allocation_checks", "allocations", "frees", "sessions", "session_allocations", "session_frees")
    rows = {name: dict(module=name, original=info["bytes"]) for name, (_, _, info) in registry.items()}
    for level in selected or levels:
        totals = Counter()
        for name, size, recipe, counts, evidence in check_level(level, registry, delegated, manifest):
            if baseline.setdefault(name, evidence) != evidence:
                sys.exit(f"{level} {name}: proof names, cases or counters differ from O0")
            row = rows[name]
            row[level] = size
            if level == "Os":
                row["Os_recipe"] = recipe
                if not selected and size > min(row[k] for k in levels[:-1]):
                    sys.exit(f"{name}: Os exceeds the smallest fixed profile")
            row.update({key: counts[key] for key in fields})
            totals.update(counts)
        print(level, len(rows), "modules,", sum(row[level] for row in rows.values()), "bytes,",
              ", ".join(f"{totals[key]} {key}" for key in fields))
    if not selected:
        with output.open("w", newline="") as file:
            writer = csv.DictWriter(file, ("module", "original", *levels, "Os_recipe", *fields), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows.values())


if __name__ == "__main__":
    main()
