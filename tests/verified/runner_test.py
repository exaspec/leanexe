# /// script
# requires-python = ">=3.12"
# ///
"""Regression tests of the actual build and case drivers with fake external tools. Run make runner-check."""
from contextlib import chdir
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay
from record import case_manifest, check_results, full_check, full_replay, make, native_outcomes


def executable(path, body):
    path.write_text("#!/bin/bash\nset -eu\n" + body)
    path.chmod(0o755)


class Runner(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "output"
        self.out.mkdir()
        self.report = self.out / "results.json"
        self.host = self.out / "poly"
        self.exports = self.out / "poly.exports"
        self.case = "poly|f|i64|i64:3|9\n"
        executable(self.root / "lake", """
if [[ $STATUS != 0 ]]; then exit "$STATUS"; fi
dir=${!#}
name=${@: -2:1}
touch "$dir/$name".{c,v,o,depth} "$dir/${name}_glue.c"
echo f > "$dir/$name.exports"
""")
        executable(self.root / "ccomp", """
while [[ $1 != -o ]]; do shift; done
cp "$FAKE_HOST" "$2"
exit "$LINK"
""")
        self.fake = self.root / "host"
        executable(self.fake, 'echo 9\nif [[ $1 == call-stats ]]; then echo "stats 2 1"; fi\n')

    def build(self, status, aligned=False, name="poly", link=0, ending="\n"):
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", CCOMP="ccomp",
                   STATUS=str(status), LINK=str(link), FAKE_HOST=str(self.fake))
        return subprocess.run(["tests/native/verified.sh", self.out, *(["--aligned"] if aligned else [])],
                              input=f"Module:Module.compiled.module:{name}{ending}", env=env,
                              capture_output=True, text=True)

    def cases(self, data, *flags):
        return subprocess.run(["uv", "run", "tests/verified/cases.py", "--native", self.out,
                               "--report", self.report, *flags], input=data, capture_output=True, text=True)

    def test_checked_search_path(self):
        guard = Path("tests/verified/checked-env.sh").resolve()
        checked = self.root / ".lake/build/lib/lean"
        fast_build = self.root / ".lake/build-fast"
        fast = fast_build / "lib/lean"
        alias = self.root / "alias"
        fast.mkdir(parents=True)
        alias.symlink_to(fast, target_is_directory=True)
        marker = self.root / "ran"

        def check(*paths, allowed=False):
            marker.unlink(missing_ok=True)
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
            proc = subprocess.run([guard, "touch", marker], cwd=self.root, env=env,
                                  text=True, capture_output=True)
            self.assertEqual(proc.returncode, 0 if allowed else 1, proc.stderr)
            self.assertEqual(marker.exists(), allowed)

        check(checked)
        checked.mkdir(parents=True)
        check(checked, allowed=True)
        check(fast, checked)
        check(checked, alias)
        check(checked, "unused\nentry", alias)
        check("alias", checked)
        cache = fast_build.rename(self.root / "cache")
        fast_build.symlink_to(cache, target_is_directory=True)
        check(checked, allowed=True)
        check(checked, alias)
        check(cache / "lib/lean", checked)
        checked.rmdir()
        checked.symlink_to(fast, target_is_directory=True)
        check(checked)

    def test_complete_check_ignores_parent_overrides(self):
        with chdir(self.root), patch.dict(os.environ, MAKEFLAGS=" -- CHECK=layout", CHECK="layout"):
            Path("Makefile").write_text(
                "CHECK = layout cases\ncheck:\n\t$(MAKE) $(CHECK)\n"
                "layout checked-imports:\n\t@true\ncases:\n\t@echo new >build/verified/results.json\n")
            report = Path("build/verified/results.json")
            report.parent.mkdir(parents=True)
            report.write_text("old")
            stale = report.with_name("burgers-benchmark.json")
            stale.write_text("old")
            full_check(1)
            self.assertEqual(report.read_text(), "new\n")
            self.assertFalse(stale.exists())

    def test_full_replay_report(self):
        driver = Path(replay.__file__).resolve()
        executable(self.root / "lean", """
echo "$REPLAY_MODULE" >>seen
[[ $REPLAY_MODULE != "${FAIL:-}" ]]
""")
        with chdir(self.root), patch.dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}",
                                         MAKEFLAGS=" -- PATH=/missing REPLAY_MODULES=Wrong",
                                         REPLAY_MODULES="Library.Only", FAIL=""):
            Path("Makefile").write_text(
                f'replay-modules:\n\tuv run "{driver}" 1 $(REPLAY_MODULES)\n')
            (replay.BUILD / "TestSupport").mkdir(parents=True)
            for name in replay.ROOTS:
                (replay.BUILD / f"{name}.olean").touch()
            (replay.BUILD / "TestSupport/Extra.olean").touch()
            (replay.BUILD / "TestSupport/Removed.olean").touch()
            Path("tests/TestSupport").mkdir(parents=True)
            Path("tests/TestSupport/Extra.lean").touch()
            make("replay-modules")
            self.assertFalse(replay.REPORT.exists())
            self.assertEqual(Path("seen").read_text(), "Library.Only\n")
            Path("seen").unlink()
            expected = [*replay.ROOTS, "TestSupport.Extra"]
            self.assertEqual(full_replay()["modules"], expected)
            self.assertEqual(Path("seen").read_text().splitlines(), expected)
            os.environ["FAIL"] = "TestSupport.Extra"
            with self.assertRaises(subprocess.CalledProcessError):
                full_replay()
            self.assertFalse(replay.REPORT.exists())

    def test_final_row_without_newline(self):
        executable(self.host, "echo stale")
        self.exports.write_text("stale\n")
        self.assertEqual(self.build(3, ending="").returncode, 3)
        self.assertFalse(self.host.exists())
        self.assertFalse(self.exports.exists())
        self.assertFalse((self.out / "outcomes.tsv").exists())
        result = self.build(0, ending="")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(native_outcomes(self.out, {"poly"})["poly"]["exports"], ["f"])

    def test_refusals(self):
        for code, aligned, name in [(3, False, "poly"), (4, True, "crc"), (4, False, "poly")]:
            for stale in [False, True]:
                with self.subTest(code=code, aligned=aligned, stale=stale):
                    if stale:
                        executable(self.out / name, "echo 9")
                        (self.out / f"{name}.exports").write_text("f\n")
                    self.assertNotEqual(self.build(code, aligned, name).returncode, 0)
                    self.assertFalse((self.out / name).exists())
                    self.assertFalse((self.out / f"{name}.exports").exists())
                    self.assertNotEqual(self.cases(self.case.replace("poly", name)).returncode, 0)

    def test_expected_refusal(self):
        self.assertEqual(self.build(4, aligned=True).returncode, 0)
        self.assertEqual((self.out / "outcomes.tsv").read_text(), "poly\tskipped-no-alignment-proof\t4\t-\n")
        self.assertNotEqual(self.build(3, aligned=True).returncode, 0)
        self.assertFalse((self.out / "outcomes.tsv").exists())
        self.assertNotEqual(self.build(0, aligned=True).returncode, 0)
        self.assertNotEqual(self.cases(self.case, "--aligned").returncode, 0)

    def test_fresh_and_rebuilt(self):
        for _ in range(2):
            build = self.build(0)
            self.assertEqual(build.returncode, 0, build.stderr)
            digest = hashlib.sha256(self.host.read_bytes()).hexdigest()
            self.assertEqual((self.out / "outcomes.tsv").read_text(), f"poly\tbuilt\t0\t{digest}\n")
            lines = self.case + "poly|f|i64|i64:3|9|1|2\n"
            result = self.cases(lines)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(self.report.read_text()),
                             [dict(module="poly", export="f", cases=2, allocations=1,
                                   sha256=digest, casesSha256=hashlib.sha256(lines.encode()).hexdigest())])
        self.assertNotEqual(self.cases(self.case.replace("|9", "|8")).returncode, 0)
        self.assertFalse(self.report.exists())
        self.assertNotEqual(self.cases("poly|f|i64|i64:3|9|0|2\n").returncode, 0)
        self.assertNotEqual(self.cases(self.case, "--complete").returncode, 0)
        self.assertNotEqual(self.cases("").returncode, 0)
        self.assertNotEqual(self.cases(self.case + self.case.replace("|f|", "|g|")).returncode, 0)
        self.assertNotEqual(self.build(0, link=1).returncode, 0)
        self.assertFalse(self.host.exists())
        self.assertFalse(self.exports.exists())

    def test_executable_receipt(self):
        self.assertEqual(self.build(0).returncode, 0)
        self.assertEqual(native_outcomes(self.out, {"poly"})["poly"]["exports"], ["f"])
        with self.assertRaises(SystemExit):
            native_outcomes(self.out, {"poly", "other"})
        executable(self.host, "echo changed")
        with self.assertRaises(SystemExit):
            native_outcomes(self.out, {"poly"})

    def test_host_exit(self):
        for status in [0, 1]:
            executable(self.fake, f"echo 9\nexit {status}\n")
            self.assertEqual(self.build(0).returncode, 0)
            self.assertEqual(self.cases(self.case).returncode == 0, status == 0)
            calls = subprocess.run(["tests/verified/calls.sh", self.fake],
                                   input="f|i64|i64:3|9\n", text=True, capture_output=True)
            self.assertEqual(calls.returncode == 0, status == 0)

    def test_trap_requires_host_trap_exit(self):
        for status in [0, 1, 2]:
            executable(self.fake, f"echo 'wasm `unreachable` instruction executed' >&2\nexit {status}\n")
            self.assertEqual(self.build(0).returncode, 0)
            result = self.cases(self.case.replace("|9", "|trap"))
            self.assertEqual(result.returncode == 0, status == 2)

    def test_uncheckable_allocations(self):
        self.assertEqual(self.build(0).returncode, 0)
        for fields in ["9||2", "trap|0", "trap|1|2"]:
            result = self.cases(f"poly|f|i64|i64:3|{fields}\n")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("uncheckable allocation", result.stderr)

    def test_private_wasm_images(self):
        tools = self.root / "build/tools"
        tools.mkdir(parents=True)
        files = self.root / "build/verified"
        files.mkdir()
        executable(tools / "leanexe-wasmtime-host", """
if [[ $1 == compile ]]; then
  echo "$3" >> compiled
  cp "$2" "$3"
  exit 0
fi
cat "$2"
if [[ $1 == call-stats ]]; then echo "stats 3 1"; fi
""")
        runner = Path("tests/verified/cases.py").resolve()

        def run(*extra):
            return subprocess.run(["uv", "run", runner, "--precompile", "--report", self.report, *extra],
                                  input=self.case + self.case.replace("poly", "other") + self.case,
                                  cwd=self.root, text=True, capture_output=True)

        (files / "poly.wasm").write_text("9\n")
        (files / "other.wasm").write_text("9\n")
        result = run()
        self.assertEqual(result.returncode, 0, result.stderr)
        images = (self.root / "compiled").read_text().splitlines()
        self.assertEqual(len(images), 2)
        self.assertEqual(len(set(images)), 2)
        self.assertFalse(any((self.root / path).exists() for path in images))
        (files / "poly.wasm").write_text("8\n")
        self.assertNotEqual(run().returncode, 0)
        self.assertFalse(self.report.exists())
        # The chosen artifacts must drive both execution and hashing.
        selected = self.root / "optimized"
        selected.mkdir()
        (selected / "poly.wasm").write_text("9\n")
        self.assertNotEqual(run("--wasm-dir", selected).returncode, 0)
        self.assertFalse(self.report.exists())
        (selected / "other.wasm").write_text("9\n")
        result = run("--wasm-dir", selected, "--counters")
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = json.loads(self.report.read_text())
        self.assertEqual({row["sha256"] for row in rows}, {hashlib.sha256(b"9\n").hexdigest()})
        self.assertEqual([(r["module"], r["allocations"], r["allocCount"], r["freeCount"]) for r in rows],
                         [("other", 0, 3, 1), ("poly", 0, 6, 2)])
        self.assertEqual(rows[1]["countersSha256"], hashlib.sha256(b"3 1\n3 1\n").hexdigest())
        (files / "poly.wasm").write_text("9\n")
        (files / "other.wasm").unlink()
        self.assertNotEqual(run().returncode, 0)
        self.assertFalse(self.report.exists())

    def test_record_matches_each_export_its_inputs_and_binary(self):
        self.assertEqual(self.build(0).returncode, 0)
        path = self.root / "cases.txt"
        path.write_text(self.case + "crc|g|i64|i64:1|0\n" + self.case.rstrip() + "|1|2")
        manifest = case_manifest(path)
        self.assertEqual(self.cases(self.case + self.case.rstrip() + "|1|2").returncode, 0)
        rows = json.loads(self.report.read_text())
        artifacts = {"poly": hashlib.sha256(self.host.read_bytes()).hexdigest()}
        check_results(self.out, rows, manifest, artifacts)
        for bad in [[], rows + rows, [dict(rows[0], export="other")],
                    [dict(rows[0], cases=1)], [dict(rows[0], allocations=True)],
                    [dict(rows[0], allocations=0)], [dict(rows[0], sha256="old")]]:
            with self.assertRaises(SystemExit):
                check_results(self.out, bad, manifest, artifacts)
        path.write_text(path.read_text().replace("i64:3", "i64:4"))
        with self.assertRaisesRegex(SystemExit, "casesSha256 mismatch"):
            check_results(self.out, rows, case_manifest(path), artifacts)

    def test_record_validates_aligned_refusals(self):
        suite = self.root / "aligned-verified"
        suite.mkdir()
        required = set(Path("tests/native/aligned-modules.txt").read_text().split())
        lines = []
        for name in sorted(required):
            (suite / name).write_bytes(b"example")
            (suite / (name + ".exports")).write_text("f\n")
            lines.append(f"{name}\tbuilt\t0\t{hashlib.sha256(b'example').hexdigest()}\n")
        statuses = suite / "outcomes.tsv"
        skip = "poly\tskipped-no-alignment-proof\t4\t-\n"
        registered = required | {"poly"}
        statuses.write_text("".join(lines) + skip)
        self.assertEqual(native_outcomes(suite, registered)["poly"]["exit"], 4)
        (suite / "poly.exports").touch()
        with self.assertRaisesRegex(SystemExit, "stale output"):
            native_outcomes(suite, registered)
        (suite / "poly.exports").unlink()
        statuses.write_text(skip + "".join(skip.replace("poly", name) for name in required))
        with self.assertRaisesRegex(SystemExit, "unexpected outcome"):
            native_outcomes(suite, registered)


if __name__ == "__main__":
    unittest.main()
