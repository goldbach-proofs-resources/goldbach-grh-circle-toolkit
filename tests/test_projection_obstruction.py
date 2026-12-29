"""Offline command-line checks for the proper projection certificate."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


TOOLS = Path(__file__).resolve().parents[1] / "research_handoff" / "tools"
SCRIPT = TOOLS / "verify_projection_obstruction.py"


class ProjectionTest(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((TOOLS / "projection_n10.json").read_text(encoding="utf-8"))

    def run_cli(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "certificate.json"
            path.write_text(json.dumps(self.data), encoding="utf-8")
            return subprocess.run(
                [sys.executable, "-O", str(SCRIPT), str(path)],
                cwd=folder, text=True, capture_output=True, timeout=15,
            )

    def reject(self, message):
        result = self.run_cli()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(message, result.stderr)
        self.assertNotIn("PASS", result.stdout)

    def test_both_formats(self):
        result = self.run_cli()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("PASS: all 7 points", result.stdout)
        counts = [list(map(int, line.split())) for line in result.stdout.splitlines()[1:-1]]
        self.assertEqual(counts, [
            [0, 375, 41], [1, 379, 70], [2, 357, 84], [3, 389, 69],
            [4, 379, 57], [5, 375, 57], [6, 357, 68],
        ])

    def test_proper_but_unserved(self):
        self.data["witnesses"][0]["values"][8] = 6
        self.reject("unserved projected sample")

    def test_extendible_side(self):
        self.data["witnesses"][0]["side"] = 0
        self.reject("side does not certify")

    def test_invalid_output(self):
        self.data["witnesses"][0]["values"][0] = 127
        self.reject("improper table entry")

    def test_omitted_output(self):
        self.data["witnesses"][3]["values"].pop()
        self.reject("wrong table length")

    def test_repeated_point(self):
        self.data["witnesses"][1] = self.data["witnesses"][0]
        self.reject("duplicate or missing point")

    def test_vc_condition(self):
        self.data["concepts"] = list(range(8))
        self.reject("shattered triple")

    def test_non_integer(self):
        self.data["witnesses"][0]["point"] = False
        self.reject("invalid point")


if __name__ == "__main__":
    unittest.main()
