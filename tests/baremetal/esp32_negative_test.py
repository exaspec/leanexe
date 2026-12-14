# /// script
# requires-python = ">=3.12"
# ///
"""Check the two Lean diagnostics accepted by the ESP32 image mutation test."""
import runpy
import unittest


rejected = runpy.run_path("tests/baremetal/esp32-file-negative.py")["rejected"]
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


if __name__ == "__main__":
    unittest.main()
