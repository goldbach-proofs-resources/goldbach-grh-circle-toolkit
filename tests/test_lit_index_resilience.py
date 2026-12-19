"""Keep offline statistics useful beside damaged local metadata and state."""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import lit_index


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data), encoding="utf-8")


class StatsResilienceTests(unittest.TestCase):
    def run_stats(self, root):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = lit_index.main(["--root", str(root), "--stats"])
        self.assertEqual(rc, 0, err.getvalue())
        return json.loads(out.getvalue()), err.getvalue()

    def test_malformed_nested_objects_do_not_hide_valid_records(self):
        for field in ("audit", "taxonomy", "lifecycle"):
            for value in (["bad"], "bad", 7, True):
                with self.subTest(field=field, value=value), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    write_json(root / "docs/literature/index.d/bad.json",
                               {"id": "bad", field: value})
                    write_json(root / "docs/literature/index.d/good.json", {
                        "id": "good", "audit": {"status": "VERIFIED_SOUND"},
                        "taxonomy": {"domains": ["goldbach-binary"]},
                        "lifecycle": {"watch_for_updates": True},
                    })
                    stats, err = self.run_stats(root)
                    self.assertEqual(stats["accepted_total"], 2)
                    self.assertEqual(stats["by_audit_status"],
                                     {"VERIFIED_SOUND": 1, "unknown": 1})
                    self.assertEqual(stats["by_domain"], {"goldbach-binary": 1})
                    self.assertEqual(stats["watch_for_updates_total"], 1)
                    self.assertIn("bad", err)
                    self.assertIn(field, err)

    def test_domain_statistics_do_not_count_string_characters_or_non_strings(self):
        for domains, expected in (("circle-method", {}), (17, {}),
                                  (["circle-method", 7, None], {"circle-method": 1})):
            with self.subTest(domains=domains), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                write_json(root / "docs/literature/index.d/item.json",
                           {"id": "item", "taxonomy": {"domains": domains}})
                stats, err = self.run_stats(root)
                self.assertEqual(stats["by_domain"], expected)
                self.assertIn("domains", err)

    def test_only_boolean_true_counts_as_watched(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for index, flag in enumerate((True, False, "false", 1, None)):
                write_json(root / f"docs/literature/index.d/item-{index}.json", {
                    "id": f"item-{index}", "lifecycle": {"watch_for_updates": flag},
                })
            stats, _ = self.run_stats(root)
            self.assertEqual(stats["accepted_total"], 5)
            self.assertEqual(stats["watch_for_updates_total"], 1)

    def test_corrupt_watermark_shards_do_not_interrupt_valid_merge(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            directory = root / lit_index.WATERMARKS_DIR_REL
            write_json(directory / "a-valid.json", {
                "source": "arxiv", "last_synced_utc": "2026-12-01T00:00:00Z",
            })
            (directory / "b-encoding.json").write_bytes(b"\xff")
            (directory / "c-json.json").write_text("{bad", encoding="utf-8")
            (directory / "d-directory.json").mkdir()
            write_json(directory / "e-valid.json", {
                "sources": {"arxiv": "2026-12-02T00:00:00Z",
                            "github": "2026-12-03T00:00:00Z"},
            })
            stats, err = self.run_stats(root)
            self.assertEqual(stats["watermarks"], {
                "arxiv": "2026-12-02T00:00:00Z", "github": "2026-12-03T00:00:00Z",
            })
            for name in ("b-encoding.json", "c-json.json", "d-directory.json"):
                self.assertIn(name, err)
            self.assertNotIn("Traceback", err)


if __name__ == "__main__":
    unittest.main()
