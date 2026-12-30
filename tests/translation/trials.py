# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check and time seven external Wasm files against O3 and runtime."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests/performance").resolve()))
from check import BASE, HERE, LEAN, OUT, ROOT, RUNTIME, audit, digest, execute, run, verify
from file import proof_text
import translation as bench

DIRECTORY = OUT / "trials"
TRIALS = {
    "signed": ("Signed", ["triple"]),
    "wgsl": ("Scan", ["wordScan"]),
    "drone": ("Planner", ["advance", "best", "extend", "initial", "output"]),
}
COUNTS = {"triple": {131072: 128, 1048576: 16}, "wordScan": {4096: 256, 131072: 16},
          "compute": {15: 32, 64: 8}}


def batches(key, module, source, export):
    stem, _ = TRIALS[key]
    lemma = stem[0].lower() + stem[1:]
    text = "import TestSupport.TranslationTrials\n" + proof_text(module, source, export, "scale-add")
    for ns in ("base", "optimized"):
        text += f"""
theorem {ns}.batches : Translation.Trials.{stem}Runs {ns}.bytes :=
  Translation.Trials.{lemma}Runs {ns}.file

#print axioms {ns}.batches
"""
    return text


def proposals():
    return {f"{key}.{name}": {"O3": BASE / f"{key}.wasm", "runtime": RUNTIME / f"{key}.wasm",
                              "candidate": HERE / "trials" / f"{key}.{name}.wasm"}
            for key, (_, names) in TRIALS.items() for name in names}


def check(key, export, paths, lines):
    entries = [line.split(":") for line in Path("tests/verified/modules.txt").read_text().splitlines()]
    [(module, source)] = [(m, s) for m, s, k in entries if k == key]
    base, output = paths["O3"], paths["candidate"]
    canonical = Path("build/verified") / base.name
    hashes = {label: digest(p) for label, p in paths.items()}
    original = digest(canonical)
    if base.read_bytes() != paths["runtime"].read_bytes():
        raise ValueError(f"{key}: expected identical O3 and runtime baselines")
    print(f"Checking {key}.{export}", flush=True)
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Translation_") as tmp:
        work = Path(tmp)
        (work / "base.wasm").write_bytes(base.read_bytes())
        (work / "output.wasm").write_bytes(output.read_bytes())
        run("wasm-tools", "validate", work / "output.wasm")
        run(*LEAN, "--run", HERE / "Inspect.lean", export, work / "base.wasm", work / "output.wasm")
        src = work / "Batch.lean"
        src.write_text(batches(key, module, source, export))
        sha = digest(src)
        scope = [*LEAN, "--run", HERE / "Audit.lean", "--single", export, "scale-add",
                 key, base, output, f"TestSupport.{work.name}.Batch"]
        seconds = verify(work, "Batch", scope)
        seconds["batches"] = run(*audit(work, "Batch", key, output))
        (work / base.name).write_bytes((work / "output.wasm").read_bytes())
        cases = execute(key, work, work, lines)
        for folder in (canonical.parent, BASE):
            if cases != execute(key, folder, work, lines):
                raise ValueError(f"{key}: results or counters differ from {folder}")
        if (digest(canonical) != original or digest(src) != sha
                or any(digest(p) != hashes[k] for k, p in paths.items())
                or digest(work / base.name) != hashes["candidate"]
                or digest(work / "base.wasm") != hashes["O3"]
                or digest(work / "output.wasm") != hashes["candidate"]):
            raise ValueError(f"{key}: inputs changed during verification")
        dest = DIRECTORY / f"{key}.{export}"
        dest.mkdir(exist_ok=True)
        for p in (src, work / "base.wasm", work / "output.wasm"):
            (dest / p.name).write_bytes(p.read_bytes())
    return dict(module=key, export=export, sha256=hashes, proof=sha, seconds=seconds,
                canonical=original, cases=cases)


def tasks(files, lines, saved):
    jobs, probes = {}, {}
    for pair, paths in files.items():
        key, _ = pair.split(".")
        cases = {}
        for line in lines:
            if not line.startswith(key + "|"):
                continue
            spec, count, limit = line.rsplit("|", 2)
            _, name, kind, raw, _ = spec.split("|")
            shape = {"signed": ("triple", "i64"), "wgsl": ("wordScan", "array-u64"),
                     "drone": ("compute", "array-u64")}
            if (name, kind) != shape[key]:
                raise ValueError(f"{key}: unexpected entry point or result type")
            paths4 = {key: dict(paths, repeat=paths["O3"])}
            case, row, commands, answer = bench.workload(spec, paths4, False, saved, counts=COUNTS)
            n, calls = row["n"], row["calls"]
            cost = 8 * n + 56
            expected = {"signed": 0, "wgsl": 2 * cost, "drone": cost + 2251064}[key]
            if case in cases or int(count) != calls or int(limit) != 4096 + (calls + 1) * expected:
                raise ValueError(f"{case}: duplicate input, wrong count or heap limit")
            if key == "signed":
                args = [f"i64:{n}", f"i64:{2**64 - 7}"]
            elif key == "wgsl":
                file = {4096: "words-4k", 131072: "words-1m"}[n]
                args = [f"file-u64:build/performance/inputs/{file}.bin", f"i64:{n}"]
            else:
                args = [f"file-u64:build/performance/inputs/terrain-{n}.bin"]
            if raw.split() != args:
                raise ValueError(f"{case}: arguments differ from the batch specification")
            row.update(example=pair, heap_limit=int(limit))
            jobs[f"{pair}/{case}"] = row, commands, answer
            cases[case] = dict(name=row["export"], args=row["args"], calls=calls,
                               answer=answer, limit=int(limit))
        if len(cases) != 2:
            raise ValueError(f"{pair}: expected two sizes")
        probes[pair] = dict(base=str(paths["O3"]), output=str(paths["candidate"]), cases=cases)
    raw = subprocess.check_output(["node", HERE / "trials.mjs"], input=json.dumps(probes).encode())
    report = json.loads(raw)
    for pair, paths in files.items():
        row = report[pair]
        if row["base"] != digest(paths["O3"]) or row["output"] != digest(paths["candidate"]):
            raise ValueError(f"{pair}: memory test used different files")
        for case in probes[pair]["cases"]:
            data = row["cases"][case]
            counters = jobs[f"{pair}/{case}"][0]["counters"]["candidate"]
            if data["state"]["first"] != [counters["allocations"], counters["frees"]]:
                raise ValueError(f"{pair}/{case}: Node and Wasmtime allocation counts differ")
    return jobs, report


def measure(args, files, checked, saved, lines, core):
    os.sched_setaffinity(0, {core})
    env = bench.environment(core, args)
    with TemporaryDirectory(dir=bench.ROOT) as tmp:
        copies, hashes = {}, {}
        for i, (pair, paths) in enumerate(files.items()):
            copies[pair] = {}
            for j, (label, path) in enumerate(paths.items()):
                copy = Path(tmp) / f"{i:02}{j}.wasm"
                copy.write_bytes(path.read_bytes())
                copies[pair][label] = copy
                hashes[copy] = checked[pair]["sha256"][label]
        if any(digest(p) != sha for p, sha in hashes.items()):
            raise ValueError("different files before timing")
        jobs, probes = tasks(copies, lines, saved)
        cases = bench.measure(jobs)
        modules = bench.compilation(copies, args.objcopy)
        if any(digest(p) != sha for p, sha in hashes.items()):
            raise ValueError("different files after timing")
    after = bench.environment(core, args)
    if (dict(after, start=env["start"]) != env or proposals() != files
            or any(bench.info(Path(p)) != data for p, data in saved.items())):
        raise ValueError("benchmark files or environment changed")
    for pair, report in modules.items():
        if report["code"]["O3"] != report["code"]["runtime"]:
            raise ValueError(f"{pair}: baseline code changed")
    report = dict(environment=env, inputs=saved, checked=checked, cases=cases, modules=modules,
                  probes=probes, node=bench.output("node", "--version"),
                  objcopy=bench.output(args.objcopy, "--version").splitlines()[0],
                  samples=saved[str(DIRECTORY / "inputs.txt")]["sha256"])
    dest = DIRECTORY / f"{env['architecture']}-{core}-{env['start'].replace(':', '')}"
    bench.save(dest, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--objcopy", required=True)
    parser.set_defaults(level="trials", native=False)
    args = parser.parse_args()
    if os.environ.get("LEANEXE_HOST_PARALLEL_COMPILATION") != "0":
        parser.error("use WORKERS=1 for single-threaded Wasmtime compilation")
    core = int(os.environ.get("BENCH_CORE", min(os.sched_getaffinity(0))))
    if core not in os.sched_getaffinity(0):
        parser.error(f"CPU {core} is unavailable")
    files = proposals()
    samples = DIRECTORY / "inputs.txt"
    cases = DIRECTORY / "cases.txt"
    saved = {str(p): bench.info(p) for p in (bench.OUT / "process", bench.OUT / "validate", samples, cases)}
    saved.update({str(p): bench.info(p) for paths in files.values() for p in paths.values()})
    tests = {key: bytearray() for key in TRIALS}
    with cases.open("rb") as stream:
        for line in stream:
            key = line.partition(b"|")[0].decode()
            if key in tests:
                tests[key].extend(line)
    checked = {}
    for pair, paths in files.items():
        key, name = pair.split(".")
        checked[pair] = check(key, name, paths, tests[key])
    (DIRECTORY / "checked.json").write_text(json.dumps(checked, indent=2) + "\n")
    lines = samples.read_text().splitlines()
    if len(lines) != sum(map(len, COUNTS.values())):
        raise ValueError("missing or duplicate workload")
    measure(args, files, checked, saved, lines, core)


if __name__ == "__main__":
    main()
