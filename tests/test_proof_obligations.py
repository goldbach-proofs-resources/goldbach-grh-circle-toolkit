"""Offline regression cases for the three-layer proof plan."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import proof_obligations as P

GRAPH = ROOT / "docs/tooling/three_layer_obligations.json"


class ObligationsTest(unittest.TestCase):
    def setUp(self):
        self.g = json.loads(GRAPH.read_text(encoding="utf-8"), object_pairs_hook=P.unique)

    def test_real_root_needs_independent_input(self):
        result = P.plan(self.g)
        self.assertFalse(result["plan_complete"])
        self.assertEqual(result["open_inputs"], ["TailBounds"])
        self.assertEqual(result["order"], ["AtFour"])
        self.assertNotIn("At128", result["nodes"])
        lean = P.lean(self.g, result)
        self.assertNotIn("theorem assembled", lean)
        self.assertIn("tail_iff_margins.mp", lean)
        self.assertIn("tail_iff_margins.mpr", lean)
        self.assertIn("goldbach_of_split", lean)

    def test_boundary_and_finite_witness(self):
        self.assertTrue(P.plan(self.g, "InvalidFour")["plan_complete"])
        report = P.plan(self.g, "Margin128")
        self.assertEqual(report["order"], ["At128", "Margin128"])
        source = P.lean(self.g, report)
        self.assertIn("at128_iff_margin.mp", source)
        self.assertIn("theorem assembled", source)
        self.assertNotIn("Goldbach :=", source)
        self.assertNotIn("TailPairs", source)

    def test_iff_cannot_start_itself(self):
        del self.g["nodes"]["At128"]["proof"]
        report = P.plan(self.g, "Margin128")
        self.assertEqual(report["open_inputs"], [])
        self.assertEqual(report["unresolved"], ["At128", "Margin128"])
        self.assertFalse(report["plan_complete"])

    def test_all_inputs_required_and_unused_alternative_pruned(self):
        self.g["nodes"]["TailBounds"] = {"summary": "synthetic", "proof": "hypothetical"}
        r = P.plan(self.g)
        self.assertEqual(r["order"], ["AtFour", "TailBounds", "TailMargins", "TailPairs", "Goldbach"])
        self.assertEqual(r["unresolved"], [])
        self.assertEqual(len(r["steps"]), 5)
        self.assertIn("theorem assembled", P.lean(self.g, r))
        del self.g["nodes"]["AtFour"]["proof"]
        self.assertEqual(P.plan(self.g)["open_inputs"], ["AtFour"])

    def test_longer_cycle_with_partial_support_stays_open(self):
        self.g["rules"].append({"theorem": "loop", "goal": "TailBounds",
                                "needs": ["AtFour", "Goldbach"]})
        self.assertFalse(P.plan(self.g)["plan_complete"])

    def test_evidence_is_never_a_proof(self):
        for label in ("numerical", "conditional", "excluded"):
            self.g["nodes"]["TailBounds"]["evidence"] = label
            self.assertFalse(P.plan(self.g)["plan_complete"])

    def test_bad_graph_and_untrusted_identifiers(self):
        for key, value in (("root", "Unknown"), ("module", "Mathlib\n#check Nat"),
                           ("namespace", "A..B"), ("nodes", [])):
            with self.assertRaises(ValueError):
                P.plan({**self.g, key: value})
        with self.assertRaises(ValueError):
            json.loads('{"root":"A", "root":"B"}', object_pairs_hook=P.unique)
        self.g["rules"][0]["needs"] = []
        with self.assertRaises(ValueError):
            P.plan(self.g)
        self.g["rules"][0]["needs"] = ["Missing"]
        with self.assertRaises(ValueError):
            P.plan(self.g)

    def test_cli_exit_codes(self):
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(P.main([str(GRAPH)]), 0)
            self.assertEqual(P.main([str(GRAPH), "--require-complete"]), 1)
            self.assertEqual(P.main([str(GRAPH), "--root", "Margin128", "--require-complete"]), 0)
            with self.assertRaises(SystemExit) as err:
                P.main([str(GRAPH), "--root", "Unknown"])
            self.assertEqual(err.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
