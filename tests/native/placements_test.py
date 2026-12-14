# /// script
# requires-python = ">=3.12"
# ///
"""Check placement comparisons without an architecture-specific toolchain."""
import unittest

from placements import compare, OFFSETS, WORKLOADS


def sample(aligned):
    return dict(aligned=aligned, settings=dict(arch="aarch64", rounds=2),
                results={name: "digest" for name in WORKLOADS},
                nsPerCall={name: {k: [80, 80] if aligned else [90, 110] for k in OFFSETS}
                           for name in WORKLOADS})


class Comparison(unittest.TestCase):
    def test_mean_across_placements(self):
        rows = compare(sample(False), sample(True))
        self.assertEqual(set(rows), set(WORKLOADS))
        self.assertAlmostEqual(rows["sort"]["changePercent"], -20)

    def test_incomplete_or_invalid_measurement(self):
        for group in [[], [80], [0, 80], [float("nan"), 80]]:
            run = sample(True)
            run["nsPerCall"]["sort"]["4"] = group
            with self.assertRaises(ValueError):
                compare(sample(False), run)
        run = sample(True)
        del run["nsPerCall"]["sort"]["60"]
        with self.assertRaises(ValueError):
            compare(sample(False), run)

    def test_unpaired(self):
        for field, key in [("settings", "arch"), ("results", "sha3")]:
            run = sample(True)
            run[field][key] = "changed"
            with self.assertRaises(ValueError):
                compare(sample(False), run)
        with self.assertRaises(ValueError):
            compare(sample(True), sample(False))


if __name__ == "__main__":
    unittest.main()
