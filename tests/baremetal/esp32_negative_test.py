# /// script
# requires-python = ">=3.12"
# ///
"""Check the Lean diagnostics and publication of ESP32 image mutation results."""
from hashlib import sha256
import io
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


driver = runpy.run_path("tests/baremetal/esp32-file-negative.py")
rejected = driver["rejected"]
KERNEL = """Esp32c3File.lean:25:2: error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (directFileOk echoProgram echoBytes echoSize = true) = true →
    decide (directFileOk echoProgram echoBytes echoSize = true) = true
"""
TACTIC = """IntFile.lean:99:2: error: Tactic `decide` proved that the proposition
  tailPartOk (intWords intInit) 2048 intSizes udivmod64 intBytes sramProgOffset 240 = true
is false
"""


class ImageDecision(unittest.TestCase):
    def test_expected_decision(self):
        self.assertTrue(rejected(KERNEL, "directFileOk"))
        self.assertTrue(rejected(TACTIC, "tailPartOk"))

    def test_refuse_unrelated_failures(self):
        self.assertFalse(rejected(KERNEL, "tailPartOk"))
        self.assertFalse(rejected(TACTIC, "directFileOk"))
        self.assertFalse(rejected(KERNEL.replace("Eq.refl true", "Eq.refl false"), "directFileOk"))
        self.assertFalse(rejected("error: unknown identifier directFileOk", "directFileOk"))
        self.assertFalse(rejected(KERNEL + TACTIC, "tailPartOk"))


class ImageReport(unittest.TestCase):
    def setUp(self):
        self.directory = Path(self.enterContext(TemporaryDirectory()))
        self.report = self.directory / "mutations.json"
        self.report.write_text("stale")
        self.sources = {}
        for index, (image, module, predicate) in enumerate(driver["IMAGES"]):
            source = self.directory / f"{image}.bin"
            data = bytes([index, 0, 255])
            source.write_bytes(data)
            source.with_suffix(".bin.sha256").write_text(f"{sha256(data).hexdigest()}  {source.name}\n")
            self.sources[module] = (source, data, predicate)
        self.real_run = subprocess.run
        self.enterContext(patch("subprocess.run", side_effect=self.check_copy))

    def check_copy(self, argv, **kwargs):
        if argv[0] == "sha256sum":
            return self.real_run(argv, **kwargs)
        self.assertEqual(argv[0], "tests/axioms.sh")
        source, data, predicate = self.sources[argv[1].stem]
        self.assertEqual((Path(argv[2]) / source.name).read_bytes(), data[:-1] + b"\xfe")
        return subprocess.CompletedProcess(argv, 1, KERNEL if predicate == "directFileOk" else TACTIC)

    def test_complete_report(self):
        driver["full_check"](self.directory)
        rows = json.loads(self.report.read_text())
        for row, (module, (source, data, predicate)) in zip(rows, self.sources.items(), strict=True):
            self.assertEqual(source.read_bytes(), data)
            self.assertEqual(row, dict(image=source.name, size=3, offset=2, xor=1,
                                       sha256=sha256(data).hexdigest(),
                                       alteredSha256=sha256(data[:-1] + b"\xfe").hexdigest(),
                                       proof=f"tests/TestSupport/RV32/{module}.lean",
                                       rejectedBy=predicate))

    def test_incomplete_run_removes_stale_report(self):
        self.sources["PumpWinFile"][0].unlink()
        with self.assertRaises(FileNotFoundError):
            driver["full_check"](self.directory)
        self.assertFalse(self.report.exists())

    def test_one_image_prints_only_its_result(self):
        self.report.unlink()
        self.sources["IntFile"][0].unlink()
        with patch("sys.argv", ["driver", "--image", "pumpwin-esp32c3"]), \
                patch("sys.stdout", new_callable=io.StringIO) as output:
            driver["main"](self.directory)
        rows = [json.loads(line) for line in output.getvalue().splitlines() if line.startswith("{")]
        self.assertEqual([row["image"] for row in rows], ["pumpwin-esp32c3.bin"])
        self.assertEqual(rows[0]["rejectedBy"], "tailPartOk")
        self.assertFalse(self.report.exists())

    def test_changed_checksum_leaves_no_report(self):
        self.sources["IntFile"][0].with_suffix(".bin.sha256").write_text("stale")
        with self.assertRaisesRegex(SystemExit, "original image or checksum changed"):
            driver["full_check"](self.directory)
        self.assertFalse(self.report.exists())


if __name__ == "__main__":
    unittest.main()
