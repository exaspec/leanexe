# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check replacements in the O3 file of a registered module."""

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


def base_text(module, src, support):
    return f"""import TestSupport.{support}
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
"""


def proof_text(module, src, export, rule):
    name = json.dumps(export, ensure_ascii=False)
    return base_text(module, src, "TranslationFile") + f"""def before : Program := body_in% "base.wasm" {name}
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


BATCHES = {
    "libwordreductions": ("TranslationBatches", "Bench.Reductions"),
    "folds": ("TranslationBatches", "Bench.Folds"),
    "fold": ("TranslationBatches", "Bench.FoldRuns"),
    "signed": ("TranslationTrials", "Trials.SignedRuns"),
    "wgsl": ("TranslationTrials", "Trials.ScanRuns"),
    "drone": ("TranslationTrials", "Trials.PlannerRuns"),
}


def chain_text(module, src, steps, key):
    def quote(s):
        return json.dumps(s, ensure_ascii=False)

    text = [base_text(module, src, "TranslationChain")]
    prior = {}
    prev = "base.fixed"
    path = []
    for i, (export, rule) in enumerate(steps):
        name = quote(export)
        path.append(f"({name}, {quote(rule)})")
        ns = f"edit{i}"
        body = prior.get(export, f'body_in% "base.wasm" {name}')
        later = any(other == export for other, _ in steps[i + 1:])
        if later and rule != "loop-length":
            raise ValueError("scale-add needs the final body of its export")
        after = f'Translation.loopBody {prev} {ns}.before' if later else f'body_in% "output.wasm" {name}'
        prior[export] = f"{ns}.after"
        tactic = ("apply Translation.Applies.scale\n  prove_chain_scale" if rule == "scale-add" else
                  f"""exact Translation.Applies.loops (bytes := (Encoding.programInto {ns}.after []).getD [])
    (by decide +kernel) (by decide +kernel)""")
        text.append(f"""
def {ns}.before : Program := {body}
def {ns}.after : Program := {after}
def {ns}.output := Translation.update {prev} {name} {ns}.after

theorem {ns}.changed : Translation.Applies {prev} {quote(rule)} {ns}.before {ns}.after := by
  {tactic}

run_cmd Verified.Wasi.Reflect.emitValidity `{ns}.typed ``{ns}.output

theorem {ns}.step : Translation.Transition {prev} {ns}.output {name} {quote(rule)} :=
  Translation.transition {ns}.changed (Translation.slot {prev} {name}) rfl
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {ns}.typed.validity

#print axioms {ns}.step
""")
        prev = f"{ns}.output"
    terms = " ".join(f".cons edit{i}.step (" for i in range(len(steps))) + ".nil" + ")" * len(steps)
    text.append(f"""
def optimized.module := {prev}
def optimized.bytes : ByteArray := binary_file% "output.wasm"
def optimized.bodies : List (List UInt8) := body_bytes_in% "output.wasm"

theorem optimized.path : Translation.Chain base.module optimized.module [{", ".join(path)}] := by
  rw [base.same]
  exact {terms}

theorem optimized.encoded : Encoding.encode optimized.module = .ok optimized.bytes :=
  (Translation.parts optimized.module optimized.bytes base.sections optimized.bodies base.data
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem optimized.file : Artifact {src} optimized.module optimized.bytes :=
  Translation.Chain.file base.file optimized.path (by decide +kernel) optimized.encoded

theorem typed : Encoding.Spec.Validity.Module optimized.module := edit{len(steps) - 1}.typed.validity

#print axioms optimized.path
#print axioms optimized.encoded
transfer_artifact optimized {src} using typed
""")
    if key in BATCHES:
        support, spec = BATCHES[key]
        text.insert(0, f"import TestSupport.{support}\n")
        ns, stem = spec.split(".")
        lemma = stem[0].lower() + stem[1:]
        for name in ("base", "optimized"):
            text.append(f"""
theorem {name}.batches : Translation.{spec} {name}.bytes :=
  Translation.{ns}.{lemma} {name}.file

#print axioms {name}.batches
""")
    return "".join(text)


def parse_steps(raw):
    steps = json.loads(raw)
    if not isinstance(steps, list) or not steps:
        raise ValueError("expected a nonempty list of [export, rule] pairs")
    for step in steps:
        if not (isinstance(step, list) and len(step) == 2 and all(isinstance(s, str) for s in step)
                and step[0] and step[0].isprintable() and step[1] in RULES):
            raise ValueError("expected [export, rule] with a printable name and a supported rule")
    return steps


def check(key, export, rule, path, steps=None):
    entries = [row.split(":") for row in Path("tests/verified/modules.txt").read_text().splitlines()]
    matches = [(m, s) for m, s, k in entries if k == key]
    if len(matches) != 1:
        raise ValueError(f"expected one registered module for {key!r}")
    module, src = matches[0]
    if not steps and (not export.isprintable() or not export):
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
        source = work / "Proof.lean"
        obj = f"TestSupport.{work.name}.Proof"
        if steps:
            inspect = ["--chain", work / "base.wasm", output, *(name for name, _ in steps)]
            audit = ["--chain", key, base, path, obj, *(s for step in steps for s in step)]
            proof = chain_text(module, src, steps, key)
            request = dict(steps=steps)
        else:
            inspect = [export, work / "base.wasm", output]
            audit = ["--single", export, rule, key, base, path, obj]
            proof = proof_text(module, src, export, rule)
            request = dict(export=export, rule=rule)
        run(*LEAN, "--run", HERE / "Inspect.lean", *inspect)
        source.write_text(proof)
        files = [source, work / "base.wasm", output]
        hashes = {f.name: digest(f) for f in files}
        seconds = verify(work, "Proof", [*LEAN, "--run", HERE / "Audit.lean", *audit])
        if (hashes != {f.name: digest(f) for f in files}
                or digest(path) != hashes["output.wasm"] or digest(base) != hashes["base.wasm"]):
            raise ValueError("files changed during verification")
        record = dict(module=key, source=src, **request, sha256=hashes, seconds=seconds)
        dest = OUT / work.name
        dest.mkdir(parents=True)
        for f in files:
            (dest / f.name).write_bytes(f.read_bytes())
        (dest / "checked.json").write_text(json.dumps(record, indent=2) + "\n")
        print(dest)
        return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chain", action="store_true")
    parser.add_argument("module")
    parser.add_argument("request", help="export or JSON array of [export, rule] pairs")
    parser.add_argument("rule", nargs="?", choices=RULES)
    parser.add_argument("wasm", type=Path)
    args = parser.parse_args()
    if args.chain == bool(args.rule):
        parser.error("expected MODULE EXPORT RULE WASM or --chain MODULE STEPS WASM")
    try:
        check(args.module, args.request, args.rule, args.wasm,
              parse_steps(args.request) if args.chain else None)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    except subprocess.CalledProcessError as exc:
        raise SystemExit(f"{exc.cmd[0]} failed with status {exc.returncode}") from exc


if __name__ == "__main__":
    main()
