# /// script
# requires-python = ">=3.12"
# ///
"""Check both wire formats independently of the Wasm build."""
import importlib.util
from pathlib import Path
import unittest

from benchmark import charge, read_cases
from check import BurgersStatus

forecast = Path(__file__).parents[1] / "lineratingforecast/check.py"
spec = importlib.util.spec_from_file_location("forecast", forecast)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class Codes(unittest.TestCase):
    def test_meanings(self):
        self.assertEqual([BurgersStatus(i).name for i in range(5)],
                         ["CERTIFIED", "INVALID", "ABOVE_TOLERANCE", "INCONCLUSIVE", "OVER_BUDGET"])
        self.assertEqual([module.ForecastStatus(i).name for i in range(4)],
                         ["CERTIFIED", "INVALID", "INCONCLUSIVE", "ABOVE_THRESHOLD"])
        with self.assertRaises(ValueError):
            module.ForecastStatus(4)
        with self.assertRaises(ValueError):
            BurgersStatus(5)

    def test_corpus(self):
        cases = list(read_cases())
        self.assertEqual([charge(c) for _, _, c in cases],
                         [946428, 3784956, 946428, 604330, 975114, 409720, 5046608])
        self.assertEqual([split for split, limit, c in cases if charge(c) > limit], ["held-out"])


if __name__ == "__main__":
    unittest.main()
