# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Compare Wasmtime validation or compilation and serialization across the Wasm registry."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles
from tempfile import TemporaryDirectory

from measure import HOST, OUT, artifacts, environment, info, output, process_stats, setup


def validate(path):
    batch, process = output(OUT / "process", OUT / "validate", path).splitlines()
    calls, elapsed = map(int, batch.split())
    if min(calls, elapsed) <= 0:
        raise ValueError(f"{path}: invalid validation time or count")
    return dict(calls=calls, validation_ns=elapsed, **process_stats(process))


def compile_image(path, directory, objcopy):
    image, text = directory / "image", directory / "code"
    stats = process_stats(output(OUT / "process", HOST, "compile", path, image))
    output(objcopy, "-O", "binary", "-j", ".text", image, text)
    code = info(text)
    if not code["bytes"]:
        raise ValueError(f"{path}: missing .text")
    code["image_bytes"] = image.stat().st_size
    text.unlink()
    image.unlink()
    return stats, code


def summarize(name, level, runs, code=None):
    base, variant = (level, "grouped") if "grouped" in runs[0] else ("canonical", level)
    labels = {base, variant}
    if any(set(r) != labels for r in runs) or (code is not None and set(code) != labels):
        raise ValueError(f"{name}: unexpected variants")

    def med(label, key):
        return median(run[label][key] for run in runs)

    if code is None:
        calls, = {sample["calls"] for run in runs for sample in run.values()}
        metric = "validation_ns"
    else:
        calls, metric = 1, "process_ns"
    changes = [100 * (r[variant][metric] / r[base][metric] - 1) for r in runs]
    q1, q2, q3 = quantiles(changes, n=4, method="inclusive")
    row = dict(module=name, base=base, variant=variant, pairs=len(runs),
               base_ns=med(base, metric), variant_ns=med(variant, metric),
               change_p25_pct=round(q1, 3), change_p50_pct=round(q2, 3), change_p75_pct=round(q3, 3),
               base_kib=med(base, "peak_kib"), variant_kib=med(variant, "peak_kib"))
    if code is None:
        row.update(calls=calls, base_ns=row["base_ns"] / calls, variant_ns=row["variant_ns"] / calls)
    else:
        row.update(base_image=code[base]["image_bytes"], variant_image=code[variant]["image_bytes"],
                   base_text=code[base]["bytes"], variant_text=code[variant]["bytes"],
                   same_text=code[base]["sha256"] == code[variant]["sha256"])
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--objcopy")
    mode.add_argument("--validate", action="store_true")
    parser.set_defaults(native=False)
    args, core, pairs = setup(parser)
    env = environment(core, args)
    if args.validate:
        env["validator"] = info(OUT / "validate")
    else:
        env["objcopy"] = output(args.objcopy, "--version").splitlines()[0]
    registry = Path("tests/verified/modules.txt")
    names = [line.split(":")[2] for line in registry.read_text().splitlines()]
    if not names or len(names) != len(set(names)):
        raise ValueError("empty or duplicate registry")
    files, records = artifacts(args.level, args.group_locals, names)
    measurements, rows = {}, []
    with TemporaryDirectory(dir=OUT) as temp:
        for index, (name, paths) in enumerate(files.items()):
            code, runs = {}, []
            for turn in range(pairs):
                run = {}
                for label in (reversed(paths) if (turn + index) % 2 else paths):
                    if args.validate:
                        run[label] = validate(paths[label])
                    else:
                        run[label], result = compile_image(paths[label], Path(temp), args.objcopy)
                        if code.setdefault(label, result) != result:
                            raise ValueError(f"{name}: code or image size varied for {label}")
                runs.append(run)
            measurements[name] = dict(runs=runs) if args.validate else dict(code=code, runs=runs)
            rows.append(summarize(name, args.level, **measurements[name]))
    if (records != artifacts(args.level, args.group_locals, names)[1] or info(HOST) != env["host"]
            or (args.validate and info(OUT / "validate") != env["validator"])
            or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("benchmark files changed during the run")
    report = dict(environment=env, artifacts=records)
    report["validation" if args.validate else "modules"] = measurements
    kind = "validate" if args.validate else "compile"
    label = "grouped" if args.group_locals else "standard"
    dest = OUT / f"{kind}-{args.level}-{label}-{env['architecture']}-{core}-{env['start'].replace(':', '')}"
    with Path(f"{dest}.json.gz").open("xb") as out:
        out.write(gzip.compress(json.dumps(report, separators=(",", ":")).encode(), mtime=0))
    with Path(f"{dest}.csv").open("x", newline="") as out:
        writer = csv.DictWriter(out, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    if args.validate:
        print(len(rows), "modules,", 2 * pairs * sum(r["calls"] for r in rows), "timed validations")
    else:
        print(len(rows), "modules,", sum(r["same_text"] for r in rows), "matching code sections")
    print(f"{dest}.csv")


if __name__ == "__main__":
    main()
