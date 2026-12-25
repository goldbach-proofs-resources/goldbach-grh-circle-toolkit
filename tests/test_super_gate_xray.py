"""Offline black-box and unit tests for scripts/super_gate_xray.py (stdlib unittest only)."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "super_gate_xray.py"


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPT), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


class TestSuperGateXray(unittest.TestCase):
    def test_all_adversarial_probes_pass_json(self) -> None:
        proc = _run_cli("probes", "--json")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
        data = json.loads(proc.stdout)
        self.assertEqual(data["schema"], "super_gate_v45_probes.v1")
        results = {r["probe"]: r for r in data["results"]}
        self.assertEqual(len(results), 7)
        for name, item in results.items():
            self.assertTrue(item["passed"], msg=f"probe failed: {name}: {item}")
        self.assertEqual(results["b22-six-cycle"]["signed_score_shift_per_eps"], 3)
        self.assertEqual(results["gs05-coord"]["r_U_30"], 6)
        self.assertEqual(results["gs05-coord"]["r_V_30"], 0)
        self.assertEqual(results["gs05-coord"]["sum100_E"], 2)
        self.assertEqual(results["gs05-coord"]["sum100_H"], 0)
        self.assertEqual(results["runbo-2024-7tuple"]["hits_in_target_interval"], 0)
        self.assertGreater(results["di-p257-witness"]["sum_re"], 7.0)

    def test_single_probe_selection(self) -> None:
        proc = _run_cli("probes", "--probe", "gl2-conductor-lock", "--json")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(len(data["results"]), 1)
        self.assertEqual(data["results"][0]["probe"], "gl2-conductor-lock")
        self.assertTrue(data["results"][0]["passed"])

    def test_checklist_json_structure(self) -> None:
        proc = _run_cli("checklist", "--json")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(len(data["gates"]), 7)
        self.assertEqual(len(data["must_achieves"]), 5)
        self.assertEqual(len(data["archetypes"]), 9)
        self.assertEqual([m["id"] for m in data["must_achieves"]], ["M1", "M2", "M3", "M4", "M5"])

    def test_screen_quarantine_and_barrier_interception_on_fixture(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs" / "literature" / "rejected.d").mkdir(parents=True)
            (root / "docs" / "literature" / "index.d").mkdir(parents=True)
            (root / "docs" / "route_barriers.d").mkdir(parents=True)
            (root / "docs" / "attempts").mkdir(parents=True)

            (root / "docs" / "literature" / "rejected.d" / "bad-claim.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "id": "fixture-bad-2026",
                        "title": "Fixture multilinear Kloosterman claim",
                        "identifiers": {"arxiv_base": "9999.00001"},
                        "audit": {
                            "status": "QUARANTINED_ERRONEOUS",
                            "rejection_reasons": ["Dropped Bezout phase at growing |a| = N."],
                        },
                    }
                ),
                encoding="utf-8",
            )
            (root / "docs" / "route_barriers.d" / "fixture.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "kind": "external-route-ledger",
                        "source": {"id": "fixture-ledger", "refereed": False},
                        "entries": [
                            {
                                "id": "F-FIX-001",
                                "title": "Unsigned Kloosterman dispersion wall",
                                "status": "BARRIER",
                                "claim": "Absolute values after Cauchy save a power.",
                                "open": "Retain signed phases across moduli.",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            (root / "docs" / "attempts" / "2026-12-01-fixture.md").write_text(
                "# Fixture Kloosterman attempt\n\nBlocked on growing residue phase.\n",
                encoding="utf-8",
            )

            proc = _run_cli(
                "screen",
                "--root",
                str(root),
                "--query",
                "9999.00001",
                "Kloosterman",
                "--strict",
                "--json",
            )
            self.assertEqual(proc.returncode, 2, msg=proc.stdout + proc.stderr)
            rep = json.loads(proc.stdout)
            self.assertTrue(rep["strict_block"])
            self.assertIn("QUARANTINED_LITERATURE_HIT", rep["flags"])
            self.assertIn("KNOWN_BARRIER_OR_FALSE_HIT", rep["flags"])
            self.assertIn("PRIOR_ATTEMPT_RECORD_HIT", rep["flags"])
            self.assertIn("A5", rep["matched_archetypes"])
            self.assertEqual(rep["quarantined_literature"][0]["id"], "fixture-bad-2026")

    def test_screen_lean_junk_value_strict_block(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_file = root / "BadStmt.lean"
            lean_file.write_text(
                "import Mathlib\n"
                "theorem bad (f : ℝ → ℝ) (h : ContDiff ℝ ⊤ f) (hc : HasCompactSupport f) : True := trivial\n",
                encoding="utf-8",
            )
            proc = _run_cli(
                "screen",
                "--root",
                str(root),
                "--lean-file",
                str(lean_file),
                "--strict",
                "--json",
            )
            self.assertEqual(proc.returncode, 2, msg=proc.stdout + proc.stderr)
            rep = json.loads(proc.stdout)
            self.assertIn("LEAN_JUNK_VALUE_HIGH_FINDING", rep["flags"])
            self.assertIn("V3", rep["lean_audit"]["high_rules"])

    def test_screen_requires_query_or_lean_file(self) -> None:
        proc = _run_cli("screen")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("ERROR:", proc.stderr)

    def test_screen_rejects_missing_lean_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = _run_cli("screen", "--root", tmp, "--lean-file", str(Path(tmp) / "missing.lean"))
            self.assertEqual(proc.returncode, 2)
            self.assertIn("ERROR:", proc.stderr)


if __name__ == "__main__":
    unittest.main()
