# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Compare the cost of compiling and serializing one Wasm module per Wasmtime process."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles
from tempfile import TemporaryDirectory

from measure import HOST, OUT, artifacts, environment, info, output, process_stats, setup


def sample(path, directory, objcopy):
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


def summarize(name, level, code, runs):
    base, variant = (level, "grouped") if "grouped" in code else ("canonical", level)
    if set(code) != {base, variant}:
        raise ValueError(f"{name}: unexpected compilation variants")

    def med(label, key):
        return median(run[label][key] for run in runs)

    changes = [100 * (r[variant]["process_ns"] / r[base]["process_ns"] - 1) for r in runs]
    q1, q2, q3 = quantiles(changes, n=4, method="inclusive")
    return dict(module=name, base=base, variant=variant, pairs=len(runs),
                base_ns=med(base, "process_ns"), variant_ns=med(variant, "process_ns"),
                change_p25_pct=round(q1, 3), change_p50_pct=round(q2, 3), change_p75_pct=round(q3, 3),
                base_kib=med(base, "peak_kib"), variant_kib=med(variant, "peak_kib"),
                base_image=code[base]["image_bytes"], variant_image=code[variant]["image_bytes"],
                base_text=code[base]["bytes"], variant_text=code[variant]["bytes"],
                same_text=code[base]["sha256"] == code[variant]["sha256"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objcopy", required=True)
    parser.set_defaults(native=False)
    args, core, pairs = setup(parser)
    env = environment(core, args)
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
                    run[label], result = sample(paths[label], Path(temp), args.objcopy)
                    if code.setdefault(label, result) != result:
                        raise ValueError(f"{name}: code or image size varied for {label}")
                runs.append(run)
            measurements[name] = dict(code=code, runs=runs)
            rows.append(summarize(name, args.level, code, runs))
    if (records != artifacts(args.level, args.group_locals, names)[1] or info(HOST) != env["host"]
            or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("benchmark files changed during the run")
    report = dict(environment=env, artifacts=records, modules=measurements)
    label = "grouped" if args.group_locals else "standard"
    dest = OUT / f"compile-{args.level}-{label}-{env['architecture']}-{core}-{env['start'].replace(':', '')}"
    with Path(f"{dest}.json.gz").open("xb") as out:
        out.write(gzip.compress(json.dumps(report, separators=(",", ":")).encode(), mtime=0))
    with Path(f"{dest}.csv").open("x", newline="") as out:
        writer = csv.DictWriter(out, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(len(rows), "modules,", sum(r["same_text"] for r in rows), "matching code sections")
    print(f"{dest}.csv")


if __name__ == "__main__":
    main()
