"""URL-only literature identities must retain meaningful resource parameters."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import lit_dedup


class URLIdentityTests(unittest.TestCase):
    def test_distinct_parameters_remain_distinct_in_batch(self):
        pairs = (
            ("https://example.org/paper;id=1", "https://example.org/paper;id=2"),
            ("https://example.org/paper;id=1", "https://example.org/paper"),
            ("https://example.org/paper?revision=", "https://example.org/paper"),
            ("https://example.org/paper?revision=&id=1", "https://example.org/paper?id=1"),
        )
        for first, second in pairs:
            with self.subTest(first=first, second=second), tempfile.TemporaryDirectory() as tmp:
                idx = lit_dedup.DedupIndex(Path(tmp))
                for name, url in (("first", first), ("second", second)):
                    result = idx.classify_candidate({"id": name, "url": url})
                    self.assertEqual(result["decision"], "NEW_CANDIDATE")
                self.assertNotEqual(lit_dedup.normalize_url(first), lit_dedup.normalize_url(second))

    def test_tracking_and_query_order_still_normalize(self):
        for url, expected in (
            ("https://www.EXAMPLE.org/paper;id=1?b=2&a=&utm_source=x#section",
             "example.org/paper;id=1?a=&b=2"),
            ("https://example.org/paper?utm_source=&ref=", "example.org/paper"),
            ("https://example.org/paper/?b=2&a=1", "example.org/paper?a=1&b=2"),
        ):
            with self.subTest(url=url):
                self.assertEqual(lit_dedup.normalize_url(url), expected)

    def test_curated_source_matches_equivalent_but_not_distinct_url(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shard = root / "docs/literature/index.d/first.json"
            shard.parent.mkdir(parents=True)
            shard.write_text(json.dumps({"id": "first", "acquisition": {"sources": [
                {"url": "https://example.org/paper;id=1?revision=&utm_source=feed"},
            ]}}), encoding="utf-8")
            idx = lit_dedup.DedupIndex(root)
            match = idx.classify_candidate({
                "url": "https://example.org/paper;id=1?revision=#abstract",
            })
            self.assertEqual(match["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            self.assertEqual(match["matched_id"], "first")
            self.assertEqual(idx.classify_candidate({
                "url": "https://example.org/paper;id=2?revision=",
            })["decision"], "NEW_CANDIDATE")

    def test_cli_does_not_discard_distinct_url_only_candidates(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, output = root / "in.json", root / "new.json"
            candidates = [
                {"url": "https://example.org/paper;id=1"},
                {"url": "https://example.org/paper;id=2"},
                {"url": "https://example.org/paper?revision="},
                {"url": "https://example.org/paper"},
            ]
            source.write_text(json.dumps(candidates), encoding="utf-8")
            result = subprocess.run([
                sys.executable, str(ROOT / "scripts/lit_dedup.py"), "--root", str(root),
                "--candidates", str(source), "--out-new", str(output),
            ], capture_output=True, text=True, encoding="utf-8", check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout)["new_count"], 4)
            self.assertEqual(len(json.loads(output.read_text(encoding="utf-8"))), 4)


if __name__ == "__main__":
    unittest.main()
