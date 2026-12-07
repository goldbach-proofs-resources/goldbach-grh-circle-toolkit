import io
import json
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import parallel_pretest_replay as ppr  # noqa: E402


class ParallelPretestReplayTests(unittest.TestCase):
    def test_authority_label_is_strictly_non_authoritative(self) -> None:
        verdict = ppr.build_pretest_verdict(
            module="Mathlib.Algebra.Polynomial.Basic",
            workers=4,
            status="PRETEST_PASS",
            returncode=0,
            elapsed_ms=120,
            parsed={"constants": 292, "theorems": 269, "parallel_ms": 111},
        )
        self.assertEqual(verdict["authority"], "PRETEST_ONLY_NON_AUTHORITATIVE")
        self.assertTrue(verdict["requires_official_replay"])
        self.assertEqual(verdict["schema_version"], ppr.SCHEMA_VERSION)
        self.assertEqual(len(str(verdict["harness_sha256"])), 64)

    def test_clamp_workers_bounds(self) -> None:
        self.assertEqual(ppr.clamp_workers(0, 8), 1)
        self.assertEqual(ppr.clamp_workers(-5, 8), 1)
        self.assertEqual(ppr.clamp_workers(4, 8), 4)
        self.assertEqual(ppr.clamp_workers(64, 8), 8)
        with self.assertRaises(ValueError):
            ppr.clamp_workers(4, 0)

    def test_harness_contains_required_v21_safety_invariants(self) -> None:
        src = ppr.render_lean_harness()
        # Explicit UnitId.quotInit tag (no string-name collision with non-quot `Quot`)
        self.assertIn("private inductive UnitId where", src)
        self.assertIn("| quotInit", src)
        # Uses original TheoremVal directly against committed snapEnv; zero temporary axiomDecl placeholders
        self.assertIn("snapEnv.addDeclCore 0 0 (.thmDecl info)", src)
        self.assertNotIn("tmpAxiom", src)
        # Always drains all worker tasks before returning/throwing
        self.assertIn("for t in tasks do", src)
        self.assertIn("IO.wait t", src)
        # Deterministic structured Name ordering
        self.assertIn("Name.quickLt", src)

    def test_parse_harness_output(self) -> None:
        sample = (
            "PRETEST_PAR_OK module=Mathlib.Algebra.Polynomial.Basic "
            "constants=292 theorems=269 workers=8 parallel_ms=111\n"
            "PRETEST_DIFF_OK matched_constants=292 official_ms=480\n"
        )
        parsed = ppr.parse_harness_output(sample)
        self.assertEqual(parsed["module"], "Mathlib.Algebra.Polynomial.Basic")
        self.assertEqual(parsed["constants"], 292)
        self.assertEqual(parsed["theorems"], 269)
        self.assertEqual(parsed["workers"], 8)
        self.assertEqual(parsed["parallel_ms"], 111)
        self.assertEqual(parsed["matched_constants"], 292)
        self.assertEqual(parsed["official_ms"], 480)

    def test_cli_harness_info_json(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = ppr.main(["harness-info"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["authority"], "PRETEST_ONLY_NON_AUTHORITATIVE")
        self.assertTrue(payload["requires_official_replay"])
        self.assertEqual(payload["harness_sha256"], ppr.harness_sha256())


if __name__ == "__main__":
    unittest.main()
