"""Offline CLI checks for the TM boundary-capacity research note."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

EXPERIMENT = Path(__file__).resolve().parents[1] / "docs/attempts/2026-12-26-tm-boundary-capacity"


class TmBoundaryCliTests(unittest.TestCase):
    def invoke(self, name, *args, code=0):
        result = subprocess.run(
            [sys.executable, "-B", str(EXPERIMENT / name), *args],
            capture_output=True, encoding="utf-8", timeout=30,
        )
        self.assertEqual(result.returncode, code, result.stderr)
        return result

    def test_rule_and_machine_are_distinct(self):
        cmd = ["capacity18.py", "--rule", "p**2 >= q**2"]
        small = json.loads(self.invoke(*cmd, "--power", "20").stdout)
        self.assertEqual(small["machine"]["verdict"], "INCONCLUSIVE")
        self.assertEqual(small["finite_check"]["violation"]["N"], 8)
        large = json.loads(self.invoke(*cmd, "--through", "6", "--power", "64", "--cutoff", "48").stdout)
        self.assertIsNone(large["finite_check"]["violation"])
        self.assertEqual(large["input"]["C"], 11)
        self.assertEqual(large["machine"]["verdict"], "EXCLUDED")
        self.assertEqual(large["machine"]["steps"], 4396)

    def test_machine_grid_and_limit(self):
        self.invoke("test_capacity18.py")
        out = self.invoke("capacity18.py", "--raw", "3", "5", "16", "--limit", "1", code=2)
        self.assertEqual(json.loads(out.stdout)["machine"]["verdict"], "STEP_LIMIT")
        rows = self.invoke("capacity18.py", "--table").stdout.splitlines()
        self.assertEqual(len(rows), 18)
        self.assertTrue(all(len(line.split()) == 2 for line in rows))

    def test_unit_goal_requires_exact_tape(self):
        with tempfile.TemporaryDirectory() as temp:
            data = Path(temp) / "tiny.txt"
            cmd = ["replay_pairs.py", str(data), "--entry", "A", "--stop", "C", "--pair", "1", "2"]
            data.write_text("--- 0RB\n--- 1RC\n--- ---\n", encoding="ascii")
            self.assertIn("steps=2", self.invoke(*cmd).stdout)
            self.assertIn("STEP_LIMIT", self.invoke(*cmd, "--limit", "1", code=3).stderr)
            data.write_text("--- 1RB\n--- 1RC\n--- ---\n", encoding="ascii")
            self.assertIn("OFF_TARGET_HALT", self.invoke(*cmd, code=1).stderr)
