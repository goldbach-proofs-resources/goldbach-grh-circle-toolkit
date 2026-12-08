import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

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

    def test_validate_cache_dir_rejects_unsafe_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            proj = base / "proj"
            proj.mkdir()
            # Rejects repo root / inside repo
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(ROOT, proj)
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(ROOT / ".cache_test", proj)
            # Rejects overlapping project_dir
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(proj, proj)
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(proj / "sub", proj)
            # Rejects directory containing .git, lakefile.lean, or unrelated lakefile.toml
            git_dir = base / "has_git"
            (git_dir / ".git").mkdir(parents=True)
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(git_dir, proj)
            other_toml = base / "other_toml"
            other_toml.mkdir()
            (other_toml / "lakefile.toml").write_text('name = "other_pkg"\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                ppr._validate_cache_dir(other_toml, proj)
            # Accepts clean external dir or existing pretest_harness_pkg cache
            ok_dir = base / "ok_cache"
            ok_dir.mkdir()
            (ok_dir / "lakefile.toml").write_text('name = "pretest_harness_pkg"\n', encoding="utf-8")
            self.assertEqual(ppr._validate_cache_dir(ok_dir, proj), ok_dir.resolve())

    def test_timeout_bounds_harness_build(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            with mock.patch.object(
                ppr.subprocess,
                "run",
                side_effect=subprocess.TimeoutExpired(cmd=["lake", "build"], timeout=2),
            ) as m_run:
                verdict = ppr.run_pretest_check(
                    project_dir=proj,
                    module="Init.Prelude",
                    workers=2,
                    max_workers=4,
                    timeout_s=2,
                    diff_official=False,
                    lake_bin="lake",
                    cache_dir=None,
                )
            self.assertEqual(verdict["status"], "PRETEST_TIMEOUT")
            self.assertEqual(m_run.call_args.kwargs.get("encoding"), "utf-8")
            self.assertEqual(m_run.call_args.kwargs.get("errors"), "replace")
            self.assertIsNotNone(m_run.call_args.kwargs.get("timeout"))

    def test_utf8_output_under_pythonutf8_zero(self) -> None:
        env = os.environ.copy()
        env["PYTHONUTF8"] = "0"
        env["LC_ALL"] = "C"
        proc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "scripts" / "parallel_pretest_replay.py"), "harness-info", "--print-source"],
            env=env,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
        out = proc.stdout.decode("utf-8")
        self.assertIn("→", out)
        # Also verify _write_stdout_utf8 handles Lean math symbols (ℕ, ⊢, →) on ASCII-only stream
        raw = io.BytesIO()
        ascii_stream = io.TextIOWrapper(raw, encoding="ascii")
        with mock.patch.object(sys, "stdout", ascii_stream):
            ppr._write_stdout_utf8("error: ℕ ⊢ ∀ x → x\n")
            ascii_stream.flush()
        self.assertIn("ℕ ⊢ ∀ x → x", raw.getvalue().decode("utf-8"))


if __name__ == "__main__":
    unittest.main()
