# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check one replacement in the O3 file of a registered module."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import BASE, HERE, LEAN, OUT, ROOT, digest, run, verify

RULES = {
    "loop-length": """exact Translation.loops (bytes := (Encoding.programInto after []).getD [])
    (by decide +kernel) (by decide +kernel)""",
    "scale-add": "prove_scale_add",
}


def proof_text(module, src, export, rule):
    name = json.dumps(export, ensure_ascii=False)
    return f"""import TestSupport.TranslationFile
import {module}

open Wasm LeanExe.Optimization LeanExe.Pipeline Verified Verified.Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file base {src} aggressive "base.wasm"
def base.fixed : Wasm.Module := {{base.module with funcs := functions_in% "base.wasm"}}
theorem base.same : base.module = base.fixed :=
  Translation.identify base.file
    (Translation.parts base.fixed base.bytes base.sections base.bodies base.data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))

run_cmd Verified.Wasi.Reflect.emitValidity `base.typed ``base.fixed
theorem base.validity : Encoding.Spec.Validity.Module base.module := by
  rw [base.same]
  exact base.typed.validity

#print axioms base.same
#print axioms base.validity

def before : Program := body_in% "base.wasm" {name}
def after : Program := body_in% "output.wasm" {name}

theorem changed : Context.Same base.module before after := by
  rw [base.same]
  {RULES[rule]}

def change := Translation.replace changed
def optimized.module := Context.result change
def optimized.bytes : ByteArray := binary_file% "output.wasm"

theorem optimized.single : Translation.Single base.module optimized.module {name} before after :=
  Translation.single changed base.same (Translation.slot base.fixed {name}) rfl
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

def optimized.fixed := Translation.update base.fixed {name} after
def optimized.bodies : List (List UInt8) := body_bytes_in% "output.wasm"

theorem optimized.same : optimized.module = optimized.fixed :=
  optimized.single.eq base.same

theorem optimized.encoded : Encoding.encode optimized.module = .ok optimized.bytes := by
  rw [optimized.same]
  exact (Translation.parts optimized.fixed optimized.bytes base.sections optimized.bodies base.data
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem optimized.file : Artifact {src} optimized.module optimized.bytes :=
  Translation.file base.file change (by decide +kernel) optimized.encoded

run_cmd Verified.Wasi.Reflect.emitValidity `optimized.typed ``optimized.fixed
theorem typed : Encoding.Spec.Validity.Module optimized.module := by
  rw [optimized.same]
  exact optimized.typed.validity

#print axioms changed
#print axioms optimized.single
#print axioms optimized.same
#print axioms optimized.encoded
transfer_artifact optimized {src} using typed
"""


def check(key, export, rule, path):
    entries = [row.split(":") for row in Path("tests/verified/modules.txt").read_text().splitlines()]
    matches = [(m, s) for m, s, k in entries if k == key]
    if len(matches) != 1:
        raise ValueError(f"expected one registered module for {key!r}")
    module, src = matches[0]
    if not export.isprintable() or not export:
        raise ValueError("expected an export name")
    base = BASE / f"{key}.wasm"
    if not path.is_file():
        raise ValueError(f"expected a Wasm file at {path}")
    for target in (base, base.with_suffix(".json"), Path("build/verified") / base.name):
        if target.exists() and path.samefile(target):
            raise ValueError(f"{target} is an emission target, supply a separate file")
    with TemporaryDirectory(dir=ROOT / "TestSupport", prefix="Translation_") as tmp:
        work = Path(tmp)
        output = work / "output.wasm"
        output.write_bytes(path.read_bytes())
        run("wasm-tools", "validate", output)
        make_env = {k: v for k, v in os.environ.items()
                    if k not in ("MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "MAKEFILES", "MAKE")}
        run("make", "OPT=3", "GROUP_LOCALS=0", f"emit-opt-{key}", env=make_env)
        (work / "base.wasm").write_bytes(base.read_bytes())
        run(*LEAN, "--run", HERE / "Inspect.lean", export, work / "base.wasm", output)
        source = work / "Proof.lean"
        source.write_text(proof_text(module, src, export, rule))
        files = [source, work / "base.wasm", output]
        hashes = {f.name: digest(f) for f in files}
        audit = [*LEAN, "--run", HERE / "Audit.lean", "--single", export, rule, key,
                 base, path, f"TestSupport.{work.name}.Proof"]
        seconds = verify(work, "Proof", audit)
        if (hashes != {f.name: digest(f) for f in files}
                or digest(path) != hashes["output.wasm"] or digest(base) != hashes["base.wasm"]):
            raise ValueError("files changed during verification")
        record = dict(module=key, source=src, export=export, rule=rule, sha256=hashes, seconds=seconds)
        dest = OUT / work.name
        dest.mkdir(parents=True)
        for f in files:
            (dest / f.name).write_bytes(f.read_bytes())
        (dest / "checked.json").write_text(json.dumps(record, indent=2) + "\n")
        print(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("export")
    parser.add_argument("rule", choices=RULES)
    parser.add_argument("wasm", type=Path)
    args = parser.parse_args()
    try:
        check(args.module, args.export, args.rule, args.wasm)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    except subprocess.CalledProcessError as exc:
        raise SystemExit(f"{exc.cmd[0]} failed with status {exc.returncode}") from exc


if __name__ == "__main__":
    main()
