"""Offline CLI tests for generation and strict, whole-slot replay."""
# Copyright (c) 2026 YueNing0327. SPDX-License-Identifier: Apache-2.0

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "four_slot_screens.py"

# Synthetic incidence system. Only row 3 has a parent (row 19).
# The columns of VECTORS are integer null vectors of its coordinate-by-row
# sign matrix: -1 on incidences, +1 off them.
ROWS = [
    [0, 5], [0, 9], [1, 12], [2, 5], [2, 13], [3, 10], [4, 11],
    [4, 13], [6, 8], [6, 14], [7, 12], [8, 14], [9, 13], [10, 12],
    [0, 7, 11], [1, 7, 9], [2, 3, 8], [3, 6, 11], [4, 5, 14], [1, 2, 5, 10],
]
VECTORS = [
    [51, -3, -8, -1, 2], [-11, -2, 3, 1, 0], [-22, 1, 1, 2, -1],
    [-53, 4, 9, -17, -3], [51, -8, -8, 19, 2], [-2, -4, -4, 2, 0],
    [40, -5, -10, 0, 2], [-42, 6, 11, -18, -2], [-1, -2, -2, 11, 0],
    [-1, 3, -2, -9, 0], [20, -5, -5, 0, 2], [-1, -2, 3, -9, 0],
    [-11, 3, -2, 1, 0], [0, 5, 5, 0, -1], [-42, 6, 6, 2, -2],
    [20, 0, 0, 0, 0], [0, 5, 0, 0, 0], [0, 0, 5, 0, 0],
    [0, 0, 0, 20, 0], [0, 0, 0, 0, 1],
]


class FourSlotScreensTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.write("design.json", {"rows": ROWS})
        self.write("vectors.json", VECTORS)

    def write(self, name, value):
        (self.root / name).write_text(json.dumps(value), encoding="utf-8")

    def invoke(self, *args, error=None):
        # Validation has to work even with Python assertions disabled.
        result = subprocess.run(
            [sys.executable, "-B", "-O", str(SCRIPT),
             "--design", "design.json", "--vectors", "vectors.json", *args],
            cwd=self.root, capture_output=True, encoding="utf-8", timeout=20,
        )
        if error is not None:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr.lower())
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(result.stdout, "")
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def generate(self):
        summary = self.invoke("--out", "out")
        self.assertEqual(summary, json.loads((self.root / "out/summary.json").read_bytes()))
        return summary, json.loads((self.root / "out/screens.json").read_bytes())

    def test_generate_and_replay(self):
        summary, book = self.generate()
        self.assertEqual(summary["rows"], 20)
        self.assertEqual(summary["points"], 15)
        self.assertEqual(summary["cliques"], 100)  # includes the empty set
        self.assertEqual(summary["eligible_clique_erasure_pairs"], 1791)
        self.assertEqual(summary["undominated"], 25)
        self.assertLess(len(book), summary["undominated"])  # some triples share a screen
        self.assertEqual(summary["selected_screens"], len(book))
        self.assertEqual(summary["baseline_group_dot_tests"], 2000)
        self.assertEqual(summary["merged_group_dot_tests"], len(book) * 20)
        self.assertTrue(summary["strict_scalar_audit_passed"])
        self.assertTrue(any([3, 19] in screen for screen in book))
        # Replay an equivalent ordering, not a byte-for-byte copy.
        self.write("other.json", [[slot[::-1] for slot in screen[::-1]] for screen in book[::-1]])
        before = (self.root / "other.json").read_bytes()
        replay = self.invoke("--audit", "other.json")
        self.assertEqual((self.root / "other.json").read_bytes(), before)
        for key in ("cliques", "selected_screens", "strict_scalar_audit_passed"):
            self.assertEqual(replay[key], summary[key])

    def test_singletons_do_not_cover_the_paired_slot(self):
        _, book = self.generate()
        # Leave exactly the same row labels available as four singletons.
        # They are not the three-slot certificate containing the sum of rows 3 and 19.
        rest = [s for s in book if not all(slot in s for slot in ([0], [3, 19], [18]))]
        self.assertLess(len(rest), len(book))
        self.assertIn([[0], [3], [18], [19]], rest)
        self.write("partial.json", rest)
        self.invoke("--audit", "partial.json", error="uncovered")

    def test_erasure_exception_applies_only_to_singletons(self):
        _, book = self.generate()
        # This screen has rank four, but (0,-17,17,5,0) annihilates rows 3
        # and 19 individually as well as their sum. Neither is a singleton.
        self.write("extra.json", book + [[[3, 19], [10], [13], [15]]])
        self.invoke("--audit", "extra.json", error="erased-column")

    def test_malformed_screens(self):
        for screen, error in (
            ([[3], [3, 19]], "overlap"), ([[0, 1]], "nested"),
            ([[True]], "row index"), ([[-1]], "row index"), ([[20]], "row index"),
            ([[]], "slot"), ([], "screen"), ([[i] for i in range(5)], "screen"),
        ):
            with self.subTest(screen=screen):
                self.write("bad.json", [screen])
                self.invoke("--audit", "bad.json", error=error)

    def test_large_exact_coefficients_and_one_unit_error(self):
        scaled = [[x * 10**30 for x in v] for v in VECTORS]
        self.write("vectors.json", scaled)
        self.generate()
        scaled[0][2] += 1
        self.write("vectors.json", scaled)
        self.invoke("--audit", "out/screens.json", error="balance")

    def test_balanced_but_rank_deficient(self):
        # Zero relations satisfy every balance equality, but prove no independence.
        self.write("vectors.json", [[0] * 5 for _ in ROWS])
        self.invoke("--out", "out", error="rank")
        self.assertFalse((self.root / "out/screens.json").exists())

    def test_bad_input_and_missing_mode(self):
        self.invoke(error="error")
        self.invoke("--out", "out", "--audit", "cert.json", error="error")
        self.write("design.json", {"rows": [[0, 5, 0], *ROWS[1:]]})
        self.invoke("--out", "out", error="distinct")
        self.write("design.json", {"rows": ROWS})
        self.write("vectors.json", [[True, *VECTORS[0][1:]], *VECTORS[1:]])
        self.invoke("--out", "out", error="integer")


if __name__ == "__main__":
    unittest.main()
