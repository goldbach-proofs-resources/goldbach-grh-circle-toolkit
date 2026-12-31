import importlib.util
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

FILE = Path(__file__).resolve().parents[1] / "research_handoff/tools/x2ext_segmented_verify.py"
SPEC = importlib.util.spec_from_file_location("x2ext_segmented_verify", FILE)
verify = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(verify)


class SegmentedChebyshevTest(unittest.TestCase):
    def test_pre_jump_enclosure_detects_smaller_threshold(self):
        lo, hi = verify.rounding_bounds(5)
        ledger = [[0, 0] for _ in range(12)]
        with self.assertRaises(ArithmeticError):
            verify.check(12, 5, 5, ledger, 4, Fraction(1, 2), "left")
        ledger[5] = [lo, hi]
        verify.check(12, 5, 5, ledger, 4, Fraction(1, 2), "right")

    def test_restart_matches_uninterrupted_run(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            args = dict(q=[12, 20], limit=200, threshold=Fraction(349, 200))
            partial = root / "partial.json"
            full = root / "full.json"
            verify.verify(SimpleNamespace(**args, segment=19, checkpoint=partial, stop_after=2))
            verify.verify(SimpleNamespace(**args, segment=23, checkpoint=partial, stop_after=None))
            verify.verify(SimpleNamespace(**args, segment=50, checkpoint=full, stop_after=None))
            self.assertEqual(partial.read_text(), full.read_text())
