"""Regression tests for missing numerical output in the Red 2 note checker."""
import contextlib
import importlib.util
import io
from pathlib import Path
import unittest
from unittest.mock import patch


SOURCE = (Path(__file__).resolve().parents[1] / "docs" / "attempts" /
          "2026-12-09-red2-liouville-missed-target" / "red2_check_note_numbers.py")
spec = importlib.util.spec_from_file_location("note_numbers", SOURCE)
notes = importlib.util.module_from_spec(spec)
spec.loader.exec_module(notes)


class NoteCheckTest(unittest.TestCase):
    def check_output(self, n, layers, spread):
        output = io.StringIO()
        with patch("sys.argv", ["check", "--max-n", str(n)]), patch.object(
            notes, "run", side_effect=[layers, spread]
        ), contextlib.redirect_stdout(output):
            result = notes.main()
        return result, output.getvalue()

    def test_missing_layer_row(self):
        result, text = self.check_output(100, "", "")
        self.assertEqual(result, 1)
        self.assertIn("worst ratio at N = 100", text)

    def test_valid_partial_run(self):
        data = "100 25 1.0 2 1.0 3 1.309\n d = 1: worst 3.0 worst/budget 1.309"
        self.assertEqual(self.check_output(100, data, "")[0], 0)

    def test_missing_spread_or_zero_slope(self):
        for data in ("", "N in [19800, 20200] even\nfit ratio = 0.0 + 0.0 * sigma"):
            with self.subTest(data=data):
                result, text = self.check_output(20000, "", data)
                self.assertEqual(result, 1)
                self.assertIn("slope/threshold at N = 20000", text)
                self.assertIn("min/max at N = 20000", text)
