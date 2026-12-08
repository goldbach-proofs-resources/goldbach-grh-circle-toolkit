#!/usr/bin/env python3
"""Unit tests for `scripts/build_catalog_index.py`."""
from __future__ import annotations

import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import build_catalog_index as BCI  # noqa: E402
import check_links as CL  # noqa: E402


class BuildCatalogIndexTest(unittest.TestCase):
    @staticmethod
    def _run_main_capture(argv: list[str]) -> tuple[int, str, str]:
        out_buf = io.StringIO()
        err_buf = io.StringIO()
        with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
            rc = BCI.main(argv)
        return rc, out_buf.getvalue(), err_buf.getvalue()

    def _build_fixture_repo(self, root: Path, *, sentinel: str = "FixtureSentinelPremise77") -> None:
        (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
        (root / "lean" / "TwistedPrimeSumGRH").mkdir(parents=True)
        (root / "scripts").mkdir(parents=True)
        (root / "docs" / "catalog.d").mkdir(parents=True)
        (root / "docs" / "literature" / "index.d").mkdir(parents=True)
        (root / "docs" / "literature" / "digests").mkdir(parents=True)
        (root / "docs" / "attempts" / "index.d").mkdir(parents=True)

        # Light pure-Mathlib base module (2 lines)
        (root / "lean" / "GoldbachCircleToolkit" / "LightSieveKit.lean").write_text(
            "import Mathlib\n"
            "theorem light_sieve_bound (n : ℕ) : 0 ≤ n := Nat.zero_le n\n",
            encoding="utf-8",
            newline="\n",
        )
        # Finite residue-stage kit (should land in Polynomial/Combinatorics/Finite, NOT Minor Arcs!)
        (root / "lean" / "GoldbachCircleToolkit" / "ResidueFiberMomentKit.lean").write_text(
            "import Mathlib\n"
            "theorem residue_fiber_moment (a : ℕ) : a = a := rfl\n",
            encoding="utf-8",
            newline="\n",
        )
        # Medium Zeta module (300 lines)
        medium_body = "\n".join(
            ["import Mathlib", "import GoldbachCircleToolkit.LightSieveKit"]
            + [f"lemma med_step_{i} (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x" for i in range(298)]
        ) + "\n"
        (root / "lean" / "GoldbachCircleToolkit" / "ZetaMediumKit.lean").write_text(
            medium_body,
            encoding="utf-8",
            newline="\n",
        )
        # Heavy module (>800 lines in catalogued local closure)
        heavy_body = "\n".join(
            ["import Mathlib", "import GoldbachCircleToolkit.ZetaMediumKit"]
            + [f"theorem heavy_step_{i} (n : ℕ) : n ≤ n + 1 := Nat.le_succ n" for i in range(520)]
        ) + "\n"
        (root / "lean" / "GoldbachCircleToolkit" / "PolynomialHeavyKit.lean").write_text(
            heavy_body,
            encoding="utf-8",
            newline="\n",
        )
        # GRH-conditional module
        (root / "lean" / "TwistedPrimeSumGRH" / "MajorArcBridge.lean").write_text(
            "import Mathlib\nimport Main\n"
            "theorem grh_major_arc_bridge : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        # CLI script
        (root / "scripts" / "sample_cli.py").write_text(
            "print('ok')\n",
            encoding="utf-8",
            newline="\n",
        )

        # Monolith catalog + drop-in shards
        (root / "docs" / "tool_catalog.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "entries": [
                        {
                            "id": "LightSieveKit",
                            "kind": "lean",
                            "stage": "sieve-linnik",
                            "summary": "Lightweight Selberg sieve helper",
                            "path": "lean/GoldbachCircleToolkit/LightSieveKit.lean",
                            "import": "GoldbachCircleToolkit.LightSieveKit",
                            "imports": ["Mathlib"],
                        },
                        {
                            "id": "ResidueFiberMomentKit",
                            "kind": "lean",
                            "stage": "residue",
                            "summary": "Residue class second-moment identity",
                            "path": "lean/GoldbachCircleToolkit/ResidueFiberMomentKit.lean",
                            "import": "GoldbachCircleToolkit.ResidueFiberMomentKit",
                            "imports": ["Mathlib"],
                        },
                        {
                            "id": "ZetaMediumKit",
                            "kind": "lean",
                            "stage": "residue",
                            "summary": "Zeta zero contour bounds",
                            "path": "lean/GoldbachCircleToolkit/ZetaMediumKit.lean",
                            "import": "GoldbachCircleToolkit.ZetaMediumKit",
                            "imports": ["Mathlib", "GoldbachCircleToolkit.LightSieveKit"],
                        },
                    ],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "PolynomialHeavyKit.json").write_text(
            json.dumps(
                {
                    "id": "PolynomialHeavyKit",
                    "kind": "lean",
                    "stage": "polynomial-energy",
                    "summary": "Polynomial additive energy closure",
                    "path": "lean/GoldbachCircleToolkit/PolynomialHeavyKit.lean",
                    "import": "GoldbachCircleToolkit.PolynomialHeavyKit",
                    "imports": ["Mathlib", "GoldbachCircleToolkit.ZetaMediumKit"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "MajorArcBridge.json").write_text(
            json.dumps(
                {
                    "id": "MajorArcBridge",
                    "kind": "lean",
                    "stage": "major-arcs",
                    "summary": "Conditional GRH major-arc bridge",
                    "path": "lean/TwistedPrimeSumGRH/MajorArcBridge.lean",
                    "import": "TwistedPrimeSumGRH.MajorArcBridge",
                    "imports": ["Mathlib", "Main"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "sample_cli.json").write_text(
            json.dumps(
                {
                    "id": "sample_cli",
                    "kind": "cli",
                    "stage": "orient",
                    "summary": "Sample automation CLI",
                    "path": "scripts/sample_cli.py",
                    "argv": ["python", "scripts/sample_cli.py"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Literature shard + digest
        (root / "docs" / "literature" / "digests" / "iwaniec-sample.md").write_text(
            "# Sample Digest\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "literature" / "index.d" / "iwaniec-sample.json").write_text(
            json.dumps(
                {
                    "id": "iwaniec-sample",
                    "year": 1986,
                    "authors": ["Iwaniec, Henryk"],
                    "title": "Sample Dispersion Paper",
                    "digest_path": "docs/literature/digests/iwaniec-sample.md",
                    "one_line_takeaway": "Fixed-residue level 4/7 with B13 caveat.",
                    "taxonomy": {
                        "hypotheses": ["unconditional"],
                        "related_barriers": ["B13-kloosterman"],
                        "related_toolkit_modules": ["LightSieveKit"],
                    },
                    "audit": {"status": "VERIFIED_WITH_CAVEATS"},
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Attempt writeups testing the 3 R2 anti-mislabelling regression cases:
        # (a) `statement_seems_false = 否` (true but unprovable) listed in legacy README.md
        (root / "docs" / "attempts" / "README.md").write_text(
            "| 日期 | 任务 | 状态 | 记录 |\n"
            "| :--- | :--- | :--- | :--- |\n"
            "| 2026-12-01 | `L-goldbach-true-unprovable` | 真但不可证，`missing_lemma` 归还 | "
            "[2026-12-01-true-unprovable.md](./2026-12-01-true-unprovable.md) |\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "attempts" / "2026-12-01-true-unprovable.md").write_text(
            "# `L-goldbach-true-unprovable` — 窗口质量下界\n\n"
            "> 处理：`release(statement_seems_false = 否; reason = missing_lemma)`\n\n"
            "## 0. 结论\n\n1. 命题为真，但强度超出当前工具。\n",
            encoding="utf-8",
            newline="\n",
        )
        # (b) Conditional reduction containing `sentinel`
        (root / "docs" / "attempts" / "2026-12-03-cond-reduction.md").write_text(
            "# `L-goldbach-cond-reduction` — 条件归约\n\n"
            "## 0. 结论\n\n"
            f"1. 零占位符条件归约已记录，关联标记 `{sentinel}`。\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "attempts" / "index.d" / "2026-12-03-cond-reduction.md").write_text(
            "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
            "| :--- | :--- | :--- | :--- |\n"
            "| 2026-12-03 | `L-goldbach-cond-reduction` | 条件归约，`missing_lemma` 已释放 | "
            "[2026-12-03-cond-reduction.md](../2026-12-03-cond-reduction.md) |\n",
            encoding="utf-8",
            newline="\n",
        )
        # (c) Proth witness excluding one candidate multiplier (`排除`)
        (root / "docs" / "attempts" / "2026-12-05-candidate-witness.md").write_text(
            "# 用 Proth 证书排除一个候选数\n\n在 (144,2) 处产生素数从而排除该候选乘数。\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "attempts" / "index.d" / "2026-12-05-candidate-witness.md").write_text(
            "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
            "| :--- | :--- | :--- | :--- |\n"
            "| 2026-12-05 | 候选乘数检验 | 由 (144,2) 处的素数项排除 | "
            "[2026-12-05-candidate-witness.md](../2026-12-05-candidate-witness.md) |\n",
            encoding="utf-8",
            newline="\n",
        )

    def test_stdout_default_does_not_write_file_and_avoids_mislabelling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._build_fixture_repo(root, sentinel="UniqueRouteTokenAlpha91")

            # Default invocation prints Markdown to stdout and leaves no file on disk
            rc, out_md, err = self._run_main_capture(["--root", str(root)])
            self.assertEqual(rc, 0, err)
            self.assertFalse((root / "docs" / "CATALOG_INDEX.md").exists())

            # Sentinel from fixture data is present; non-fixture hardcoded strings & "formally audited" are absent
            self.assertIn("UniqueRouteTokenAlpha91", out_md)
            self.assertNotIn("MainTermPositive", out_md)
            self.assertNotIn("formally audited", out_md.lower())
            self.assertNotIn("Refuted Premise / Bad Cut", out_md)

            data = BCI.build_catalog_index_data(root)
            by_slug = {a["slug"]: a for a in data["attempt_notes"]}
            self.assertEqual(by_slug["2026-12-01-true-unprovable"]["reported_status"], "真但不可证，`missing_lemma` 归还")
            self.assertEqual(by_slug["2026-12-03-cond-reduction"]["reported_status"], "条件归约，`missing_lemma` 已释放")
            self.assertEqual(by_slug["2026-12-05-candidate-witness"]["reported_status"], "由 (144,2) 处的素数项排除")

            lean_by_id = {
                e["id"]: e
                for cat in data["categories"]
                for e in cat["entries"]
                if e["kind"] == "lean"
            }
            self.assertEqual(lean_by_id["LightSieveKit"]["import_scope"], "Pure-Mathlib (import-prefix)")
            self.assertEqual(lean_by_id["LightSieveKit"]["weight_tier"], "Light (<250L)")
            self.assertEqual(lean_by_id["LightSieveKit"]["category"], "sieves_buchstab_primes")

            # `residue`-stage finite/moment kit lands in polynomial_combinatorics_finite, NOT minor arcs
            self.assertEqual(lean_by_id["ResidueFiberMomentKit"]["category"], "polynomial_combinatorics_finite")
            self.assertEqual(lean_by_id["ZetaMediumKit"]["category"], "zeta_zeros_contours")
            self.assertEqual(lean_by_id["ZetaMediumKit"]["weight_tier"], "Medium (250-800L)")
            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["weight_tier"], "Heavy (>800L)")
            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["transitive_local_count"], 2)
            self.assertEqual(lean_by_id["MajorArcBridge"]["import_scope"], "GRH-Conditional (import-prefix)")

    def test_out_and_check_modes_validate_links_and_detect_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._build_fixture_repo(root)
            out_md = root / "docs" / "CATALOG_INDEX.md"

            # --check without --out must error cleanly with exit code 2
            with self.assertRaises(SystemExit) as ctx:
                self._run_main_capture(["--root", str(root), "--check"])
            self.assertEqual(ctx.exception.code, 2)

            self.assertEqual(self._run_main_capture(["--root", str(root), "--out", str(out_md), "--check"])[0], 1)
            self.assertEqual(self._run_main_capture(["--root", str(root), "--out", str(out_md)])[0], 0)
            self.assertTrue(out_md.is_file())
            self.assertNotIn(b"\r", out_md.read_bytes())
            self.assertEqual(self._run_main_capture(["--root", str(root), "--out", str(out_md), "--check"])[0], 0)

            checked, broken = CL.check_file(out_md, root)
            self.assertGreaterEqual(checked, 8)
            self.assertEqual(broken, [])

            # Drift and CRLF both cause --check to exit 1
            out_md.write_bytes(out_md.read_bytes() + b"\n<!-- drift -->\n")
            self.assertEqual(self._run_main_capture(["--root", str(root), "--out", str(out_md), "--check"])[0], 1)

            self._run_main_capture(["--root", str(root), "--out", str(out_md)])
            out_md.write_bytes(out_md.read_bytes().replace(b"\n", b"\r\n"))
            self.assertEqual(self._run_main_capture(["--root", str(root), "--out", str(out_md), "--check"])[0], 1)

    def test_json_cli_emits_valid_payload_under_non_utf8_env(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._build_fixture_repo(root)
            env = {**os.environ, "PYTHONUTF8": "0"}
            proc = subprocess.run(
                [sys.executable, str(REPO_ROOT / "scripts" / "build_catalog_index.py"), "--root", str(root), "--json"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                env=env,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            parsed = json.loads(proc.stdout)
            self.assertEqual(parsed["schema"], "goldbach_catalog_index.v2")
            self.assertEqual(len(parsed["categories"]), 8)

    def test_live_repository_builds_cleanly_without_committed_monolith(self) -> None:
        # Generated monolith must NOT be committed under docs/CATALOG_INDEX.md
        self.assertFalse((REPO_ROOT / "docs" / "CATALOG_INDEX.md").exists())

        data = BCI.build_catalog_index_data(REPO_ROOT)
        self.assertEqual(data["counts"]["canonical_categories"], 8)
        self.assertGreaterEqual(data["counts"]["lean_modules"], 150)
        self.assertGreaterEqual(data["counts"]["literature_digests"], 70)
        self.assertGreaterEqual(data["counts"]["attempt_notes"], 15)

        # Verify links resolve with 0 broken links when rendered relative to REPO_ROOT / "docs"
        md_docs = BCI.render_catalog_index_markdown(data, REPO_ROOT, base_dir=REPO_ROOT / "docs")
        self.assertEqual(
            md_docs,
            BCI.render_catalog_index_markdown(BCI.build_catalog_index_data(REPO_ROOT), REPO_ROOT, base_dir=REPO_ROOT / "docs"),
        )
        md_link_re = re.compile(r"!?\[[^\]]*\]\(\s*([^)\s]+?)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")
        checked_links = 0
        for lineno, line in enumerate(md_docs.splitlines(), 1):
            for m in md_link_re.finditer(line):
                target = m.group(1)
                if not target or target.startswith(("#", "/")) or target.lower().startswith(("http://", "https://", "mailto:")):
                    continue
                local = target.split("#", 1)[0]
                if local:
                    checked_links += 1
                    self.assertTrue(
                        ((REPO_ROOT / "docs") / local).exists(),
                        f"Broken relative link at line {lineno}: {target}",
                    )
        self.assertGreater(checked_links, 250)


if __name__ == "__main__":
    unittest.main()
