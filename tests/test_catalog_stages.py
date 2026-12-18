#!/usr/bin/env python3
"""Every catalog entry uses an allowed `stage`, and every allowed stage has an index category."""
from __future__ import annotations

import io
import json
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import build_catalog_index as B  # noqa: E402
import tool_catalog as TC  # noqa: E402


class CatalogStageTest(unittest.TestCase):
    def test_every_entry_uses_an_allowed_stage(self) -> None:
        bad = []
        for entry in TC.load_merged_entries(REPO_ROOT):
            if entry["stage"] not in TC.STAGES:
                hint = TC.STAGE_ALIASES.get(entry["stage"])
                bad.append(f"{entry['id']}: {entry['stage']!r}" + (f" (use {hint!r})" if hint else ""))
        self.assertEqual(bad, [], "stage must be one of " + ", ".join(TC.STAGES)
                         + "; see CONTRIBUTING.md, section on catalog entries")

    def test_every_allowed_stage_and_alias_has_an_index_category(self) -> None:
        for stage in [*TC.STAGES, *TC.STAGE_ALIASES]:
            with self.subTest(stage=stage):
                self.assertIn(stage, B.STAGE_NORMALIZATION_MAP)
        for alias, stage in TC.STAGE_ALIASES.items():
            with self.subTest(alias=alias):
                self.assertIn(stage, TC.STAGES)
                self.assertNotIn(alias, TC.STAGES)
                self.assertEqual(B.STAGE_NORMALIZATION_MAP[alias], B.STAGE_NORMALIZATION_MAP[stage])

    def test_the_query_cli_accepts_a_retired_alias(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            TC.main(["--root", str(REPO_ROOT), "--stage", "sieve"])
        rows = json.loads(buf.getvalue())
        self.assertTrue(rows)
        self.assertEqual({r["stage"] for r in rows}, {"sieve-linnik"})
        self.assertEqual(TC.canonical_stage(" Major Arc "), "major-arcs")
        self.assertEqual(TC.canonical_stage("verify"), "verify")


if __name__ == "__main__":
    unittest.main()
