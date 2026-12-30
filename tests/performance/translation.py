# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Measure the checked O3, runtime, and external files on one Linux CPU."""

import argparse
import csv
import gzip
from itertools import permutations
import json
import os
from pathlib import Path
from statistics import median, quantiles
from tempfile import TemporaryDirectory

from compile import compile_image, validate
from measure import APPLICATIONS, EXTRA, OUT, environment, info, output, timed, workload

ROOT = Path("build/translation")
LEVELS = ("O3", "runtime", "candidate")


def artifacts():
    checked = json.loads((ROOT / "checked.json").read_text())
    runtime = json.loads((ROOT / "runtime.json").read_text())
    if set(checked) != {"Reductions", "Folds", "Inline", "Combined"}:
        raise ValueError("incomplete example set")
    files = {}
    for name, record in checked.items():
        key = record["module"]
        if runtime["cases"][key] != record["cases"]:
            raise ValueError(f"{name}: cases or allocation counters differ")
        paths = {"O3": Path(f"build/optimized/O3/{key}.wasm"),
                 "runtime": Path(f"build/optimized/Oruntime/{key}.wasm"),
                 "candidate": Path(f"tests/translation/{name}.wasm")}
        for label, path in paths.items():
            proof = runtime if label == "runtime" else record
            if proof["sha256"][str(path)] != info(path)["sha256"]:
                raise ValueError(f"{path} differs from proof")
        files[name] = paths
    for proof in [*checked.values(), runtime]:
        for path, sha in proof["sha256"].items():
            if info(Path(path))["sha256"] != sha:
                raise ValueError(f"{path} changed after proof")
    return files, checked, runtime


def prepare(files, checked, inputs):
    tasks = {}
    path = ROOT / "inputs.txt"
    inputs[str(path)] = info(path)
    lines = path.read_text().splitlines()
    for name, paths in files.items():
        key = checked[name]["module"]
        extra = key != "libwordreductions"
        sizes = ({k: v for k, v in EXTRA.items() if k.startswith(key + ".")} if extra else
                 {k: APPLICATIONS[k] for k in ("sumArray", "productArray", "xorArray")})
        required = {f"{fn}-{n}" for fn, ns in sizes.items() for n in ns}
        versions = {key: dict(paths, repeat=paths["O3"])}
        for line in lines:
            if not line.startswith(key + "|"):
                continue
            spec, count, limit = line.rsplit("|", 2)
            case, row, commands, answer = workload(spec, versions, False, inputs, extra)
            required.remove(case)
            n, calls = row["n"], row["calls"]
            if calls != int(count) or int(limit) != 4096 + (calls + 1) * (8 * n + 56):
                raise ValueError(f"{case}: wrong count or heap limit")
            row.update(example=name, heap_limit=int(limit))
            tasks[f"{name}/{case}"] = row, commands, answer
        if required:
            raise ValueError(f"{name}: missing {sorted(required)}")
    return tasks


def measure(tasks):
    orders = list(permutations((*LEVELS, "repeat")))
    keys = list(tasks)
    for trial in (orders, orders[::-1]):
        for i, order in enumerate(trial):
            start = i % len(keys)
            for key in keys[start:] + keys[:start]:
                row, commands, answer = tasks[key]
                row["runs"].append({label: timed(commands[label], answer, row["calls"], True)
                                    for label in order})
    return {key: row for key, (row, _, _) in tasks.items()}


def compilation(files, objcopy):
    results = {}
    with TemporaryDirectory(dir=ROOT) as tmp:
        for name, paths in files.items():
            code, runs = {}, []
            for order in permutations(LEVELS):
                run = {}
                for label in order:
                    path = paths[label]
                    validation = validate(path)
                    stats, image = compile_image(path, Path(tmp), objcopy)
                    if code.setdefault(label, image) != image:
                        raise ValueError(f"{name}: compiled code or image size changed for {label}")
                    run[label] = dict(validation=validation, compilation=stats)
                runs.append(run)
            results[name] = dict(code=code, runs=runs)
    return results


def changes(runs, lhs, rhs, field):
    return [100 * (r[lhs][field] / r[rhs][field] - 1) for r in runs]


def summary(env, cases):
    for field in ("batch_ns", "process_ns", "init_ns", "peak_kib"):
        control = max(abs(median(changes(c["runs"][start:start+24], "repeat", "O3", field)))
                      for c in cases.values() for start in (0, 24))
        for key, case in cases.items():
            runs = case["runs"]
            scale = case["calls"] if field == "batch_ns" else 1
            metric = "call_ns" if field == "batch_ns" else field
            times = {k: median(r[k][field] for r in runs) / scale for k in LEVELS}
            for base in ("O3", "runtime"):
                pairs = changes(runs, "candidate", base, field)
                a, b = median(pairs[:24]), median(pairs[24:])
                q1, q3 = quantiles(pairs, n=4, method="inclusive")[::2]
                yield dict(arch=env["architecture"], cpu=env["cpu"], case=key, metric=metric,
                           **times, baseline=base, trial1_pct=a, trial2_pct=b, median_pct=median(pairs),
                           q1_pct=q1, q3_pct=q3, control_pct=control,
                           repeatable=min(a, b) > control or max(a, b) < -control)


def save(dest, report):
    env, cases = report["environment"], report["cases"]
    with Path(f"{dest}.json.gz").open("xb") as out:
        out.write(gzip.compress(json.dumps(report, separators=(",", ":")).encode(), mtime=0))
    rows = list(summary(env, cases))
    with Path(f"{dest}.csv").open("x", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for r in rows:
        if r["metric"] == "call_ns" and r["baseline"] == "O3":
            print(f"{r['case']}  ns/call  " + "  ".join(f"{k} {r[k]:.1f}" for k in LEVELS))
    print(f"{dest}.json.gz {dest}.csv")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--objcopy", required=True)
    parser.set_defaults(level="translation", native=False)
    args = parser.parse_args()
    if os.environ.get("LEANEXE_HOST_PARALLEL_COMPILATION") != "0":
        parser.error("use WORKERS=1 for single-threaded Wasmtime compilation")
    core = int(os.environ.get("BENCH_CORE", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {core})
    env = environment(core, args)
    files, checked, runtime = artifacts()
    inputs = {str(p): info(p) for p in (OUT / "process", OUT / "validate")}
    tasks = prepare(files, checked, inputs)
    cases = measure(tasks)
    modules = compilation(files, args.objcopy)
    after = environment(core, args)
    if (dict(after, start=env["start"]) != env or (files, checked, runtime) != artifacts()
            or any(info(Path(p)) != meta for p, meta in inputs.items())):
        raise ValueError("benchmark files or environment changed during the run")
    report = dict(environment=env, inputs=inputs, checked=checked, runtime=runtime, cases=cases,
                  modules=modules, objcopy=output(args.objcopy, "--version").splitlines()[0])
    dest = ROOT / f"{env['architecture']}-{core}-{env['start'].replace(':', '')}"
    save(dest, report)


if __name__ == "__main__":
    main()
