# /// script
# requires-python = ">=3.12"
# ///
"""A mismatched target or instance must stop before the driver resets its results."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


class TargetTest(unittest.TestCase):
    def test_reject_before_reset(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            driver = Path("clightn/check.py").resolve()
            for arch, endian, rocq, extra in [
                ("x86", "little", "x86_64", []),
                ("x86", "little", "aarch64", []),
                ("aarch64", "little", "x86_64", []),
                ("aarch64", "big", "aarch64", []),
                ("aarch64", "little", "aarch64", ["--instance", "unknown"]),
            ]:
                with self.subTest(arch=arch, endian=endian, rocq=rocq, flags=extra):
                    (root / "compcert.ini").write_text(f"arch={arch}\nendianness={endian}\n")
                    (root / "_CoqProject").write_text(f"-R {rocq} compcert.{rocq}\n")
                    saved = root / "build/clightn/previous"
                    saved.parent.mkdir(parents=True, exist_ok=True)
                    saved.write_text("keep")
                    run = subprocess.run(["uv", "run", driver, *extra, root], cwd=root,
                                         text=True, capture_output=True)
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn("invalid choice" if extra else "AArch64 CompCert", run.stderr)
                    self.assertEqual(saved.read_text(), "keep")


if __name__ == "__main__":
    unittest.main()
