# /// script
# requires-python = ">=3.12"
# ///
"""Regression tests of the actual build and case drivers with fake external tools. Run make runner-check."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from record import native_outcomes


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
            result = self.cases(self.case + "poly|f|i64|i64:3|9|1|2\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(self.report.read_text()),
                             [dict(module="poly", export="f", cases=2, allocations=1)])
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
""")
        runner = Path("tests/verified/cases.py").resolve()

        def run():
            return subprocess.run(["uv", "run", runner, "--precompile", "--report", self.report],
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
        (files / "poly.wasm").write_text("9\n")
        (files / "other.wasm").unlink()
        self.assertNotEqual(run().returncode, 0)
        self.assertFalse(self.report.exists())


if __name__ == "__main__":
    unittest.main()
