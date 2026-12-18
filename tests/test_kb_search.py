"""Tests for scripts/kb_search.py (stdlib unittest, offline)."""
from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import kb_search as K  # noqa: E402

NO_LEMMAS = ("attempts", "barriers", "catalog", "literature")


def write(root: Path, rel: str, payload) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    text = payload if isinstance(payload, str) else json.dumps(payload, ensure_ascii=False)
    path.write_text(text, encoding="utf-8")
    return path


def make_repo(root: Path) -> Path:
    write(root, "docs/tool_catalog.json", {"schema_version": 1, "entries": []})
    write(root, "docs/catalog.d/FooSieveKit.json", {
        "id": "FooSieveKit", "kind": "lean", "stage": "sieve-linnik",
        "summary": "筛法上界接口", "path": "lean/GoldbachCircleToolkit/FooSieveKit.lean"})
    write(root, "lean/GoldbachCircleToolkit/FooSieveKit.lean",
          "/-!\n# A weighted upper-bound sieve\n\nSelberg weights on a finite set.\n-/\n")
    write(root, "docs/catalog.d/verify.json", {
        "id": "verify", "kind": "cli", "stage": "verify", "summary": "check every module",
        "path": "verify.py"})
    write(root, "docs/literature/index.d/selberg-1947.json", {
        "id": "selberg-1947", "title": "An elementary sieve upper bound", "year": 1947,
        "one_line_takeaway": "Quadratic weights give the upper bound sieve.",
        "audit": {"status": "VERIFIED_SOUND"}, "taxonomy": {"methods": ["selberg-sieve"]}})
    write(root, "docs/route_barriers_2026.json", {"schema_version": 1, "entries": [
        {"id": "B01-parity", "category": "parity-sieve", "status": "blocked",
         "title": "奇偶性障碍阻止筛法区分素数", "summary": "线性筛无法越过奇偶极限", "tags": ["parity"]}]})
    write(root, "docs/route_barriers.d/ledger.json", {
        "schema_version": 1, "kind": "external-route-ledger", "source": {"id": "ext-ledger", "refereed": False},
        "entries": [{"id": "F-001", "title": "Flat minor arcs from a sieve", "status": "FALSE",
                     "claim": "A sieve alone flattens the minor arcs.", "url": "https://example.org/l#f-001"}]})
    write(root, "docs/attempts/README.md", (
        "# attempts\n\n| 日期 | 任务 | 状态 | 记录 |\n| :--- | :--- | :--- | :--- |\n"
        "| 2026-12-01 | `L-goldbach-cut-aaaa1111`（窗口下界） | 未完成，已释放 | [x](./2026-12-01-cut-aaaa.md) |\n"
        "| 2026-12-02 | `L-goldbach-lost-row`（无记录） | 只有索引行 | [y](./2026-12-02-lost.md) |\n"))
    write(root, "docs/attempts/index.d/README.md",
          "| 日期 | 任务 / 主题 | 状态 | 记录 |\n| :--- | :--- | :--- | :--- |\n"
          "| 2026-12-04 | `L-goldbach-...` | 模板 | [2026-12-04-slug.md](../2026-12-04-slug.md) |\n")
    write(root, "docs/attempts/index.d/2026-12-03-meta.md",
          "| 日期 | 任务 | 状态 | 记录 |\n| :--- | :--- | :--- | :--- |\n"
          "| 2026-12-03 | 带元数据的记录 | 负结果 | [z](../2026-12-03-meta.md) |\n")
    write(root, "docs/attempts/2026-12-01-cut-aaaa.md", (
        "# 尝试记录：窗口质量下界\n\n**Date**: 2026-12-01\n\n## 0. 一句话结论\n\n"
        "**真但不可证**：需要 dyadic Goldbach。\n\n## 1. 工具\n\n用到 FooSieveKit 与 verify，"
        "并撞上 B01-parity。\n"))
    write(root, "docs/attempts/2026-12-01-cut-aaaa/Reduction.lean", "theorem t : True := trivial\n")
    write(root, "docs/attempts/2026-12-03-meta.md", (
        "---\ntask: L-goldbach-meta-task\noutcome: blocked\nroute: Type II bilinear\n"
        "blocker: level of distribution above 1/2 needed\nkits: [FooSieveKit, BarKit]\n---\n"
        "# Metadata attempt\n\nBody text about bilinear forms.\n"))
    write(root, "docs/attempts/folder-only/README.md", "# Folder attempt\n\nA reusable gcd lemma.\n")
    return root


class TokenTest(unittest.TestCase):
    def test_camel_case_underscores_and_plurals(self):
        toks = K.tokens("MixedLargeSieveKit hybrid_large_sieve sums")
        for t in ("mixedlargesievekit", "mixed", "large", "sieve", "kit", "hybrid", "sum"):
            self.assertIn(t, toks)

    def test_chinese_is_split_into_character_pairs(self):
        self.assertEqual(K.tokens("奇偶性"), ["奇偶", "偶性"])
        self.assertEqual(K.tokens("筛"), ["筛"])

    def test_stop_words_are_dropped(self):
        self.assertEqual(K.tokens("the bound of a sieve"), ["bound", "sieve"])


class FrontMatterTest(unittest.TestCase):
    def test_parses_keys_and_lists(self):
        meta, problems = K.front_matter("---\noutcome: partial\nkits: [A, B]\n---\n# t\n")
        self.assertEqual(problems, [])
        self.assertEqual(meta, {"outcome": "partial", "kits": ["A", "B"]})

    def test_reports_unknown_keys_bad_outcomes_and_unclosed_blocks(self):
        _, problems = K.front_matter("---\noutcome: solved\ncolour: red\n---\n")
        self.assertEqual(len(problems), 2)
        self.assertTrue(any("colour" in p for p in problems))
        self.assertTrue(any("solved" in p for p in problems))
        _, problems = K.front_matter("---\noutcome: open\n")
        self.assertEqual(len(problems), 1)

    def test_no_block_means_no_metadata(self):
        self.assertEqual(K.front_matter("# title\n---\nkey: value\n---\n"), ({}, []))


class SourcesTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = make_repo(Path(self.tmp.name))
        self.addCleanup(self.tmp.cleanup)

    def attempts(self):
        return {d.id: d for d in K.load_sources(self.root, ("attempts",))["attempts"]}

    def test_attempts_join_write_ups_index_rows_folders_and_metadata(self):
        docs = self.attempts()
        self.assertEqual(sorted(docs), ["2026-12-01-cut-aaaa", "2026-12-02-lost", "2026-12-03-meta", "folder-only"])
        a = docs["2026-12-01-cut-aaaa"]
        self.assertEqual(a.title, "尝试记录：窗口质量下界")
        self.assertEqual(a.extra["status"], "未完成，已释放")
        self.assertEqual(a.extra["task"], "L-goldbach-cut-aaaa1111")
        self.assertEqual(a.summary, "真但不可证：需要 dyadic Goldbach。")
        self.assertEqual(a.extra["kits"], ["FooSieveKit"])  # `verify` is a cli tool, not a kit
        self.assertEqual(a.extra["barriers"], ["B01-parity"])
        self.assertEqual(a.extra["files"], ["docs/attempts/2026-12-01-cut-aaaa/Reduction.lean"])
        m = docs["2026-12-03-meta"]
        self.assertTrue(m.extra["metadata"])
        self.assertEqual((m.extra["outcome"], m.extra["task"]), ("blocked", "L-goldbach-meta-task"))
        self.assertEqual(m.summary, "level of distribution above 1/2 needed")
        self.assertEqual(m.extra["kits"], ["FooSieveKit", "BarKit"])
        self.assertEqual(m.extra["status"], "负结果")
        self.assertEqual(docs["folder-only"].path, "docs/attempts/folder-only/README.md")
        lost = docs["2026-12-02-lost"]
        self.assertEqual((lost.extra["status"], lost.path), ("只有索引行", "docs/attempts/README.md"))

    def test_trust_labels(self):
        loaded = K.load_sources(self.root, NO_LEMMAS)
        trust = {d.id: d.trust for docs in loaded.values() for d in docs}
        self.assertEqual(trust["FooSieveKit"], "lean")
        self.assertEqual(trust["verify"], "tool")
        self.assertEqual(trust["selberg-1947"], "audited")
        self.assertEqual(trust["B01-parity"], "notes")
        self.assertEqual(trust["F-001"], "unrefereed")
        self.assertEqual(trust["2026-12-03-meta"], "notes")
        self.assertTrue(set(trust.values()) <= set(K.TRUST_LEVELS))

    def test_kit_heading_comes_from_the_lean_module_doc(self):
        kit = next(d for d in K.load_catalog(self.root) if d.id == "FooSieveKit")
        self.assertEqual(kit.extra["heading"], "A weighted upper-bound sieve")

    def test_external_barrier_points_at_its_pinned_url(self):
        f = next(d for d in K.load_barriers(self.root) if d.id == "F-001")
        self.assertEqual(f.path, "https://example.org/l#f-001")

    def test_lemmas_come_from_a_lemma_index(self):
        index = {"modules": [{"name": "GoldbachCircleToolkit.FooSieveKit",
                              "path": "lean/GoldbachCircleToolkit/FooSieveKit.lean"},
                             {"name": "Examples.FooDemo", "path": "lean/Examples/FooDemo.lean"}],
                 "decls": [
                     {"name": "GoldbachCircleToolkit.Foo.upper_sieve_bound", "module": 0, "line": 7,
                      "private": False, "kind": "theorem", "statement": "(n : ℕ) : sieve n ≤ n", "tags": []},
                     {"name": "GoldbachCircleToolkit.Foo.helper", "module": 0, "line": 3,
                      "private": True, "kind": "theorem", "statement": ": True", "tags": []},
                     {"name": "fooDemo", "module": 1, "line": 2, "private": False, "kind": "theorem",
                      "statement": ": True", "tags": []}]}
        docs = {d.id: d for d in K.load_lemmas(index)}
        self.assertEqual(sorted(docs), ["GoldbachCircleToolkit.Foo.upper_sieve_bound", "fooDemo"])
        self.assertEqual(docs["GoldbachCircleToolkit.Foo.upper_sieve_bound"].path,
                         "lean/GoldbachCircleToolkit/FooSieveKit.lean:7")
        self.assertTrue(docs["fooDemo"].extra["demo"])
        hits = K.Bm25(list(docs.values())).search("upper sieve bound")
        self.assertEqual(hits[0][1].id, "GoldbachCircleToolkit.Foo.upper_sieve_bound")


class SearchTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = make_repo(Path(self.tmp.name))
        self.addCleanup(self.tmp.cleanup)

    def search(self, query, sources=NO_LEMMAS):
        return K.run_search(self.root, query, sources, limit=5, warn=lambda m: None)["sources"]

    def test_english_query_finds_kit_paper_and_ledger(self):
        res = self.search("upper bound sieve")
        self.assertEqual(res["catalog"]["hits"][0]["id"], "FooSieveKit")
        self.assertEqual(res["literature"]["hits"][0]["id"], "selberg-1947")
        self.assertEqual(res["barriers"]["hits"][0]["id"], "F-001")

    def test_chinese_query_finds_the_barrier_and_the_attempt(self):
        res = self.search("奇偶性 障碍")
        self.assertEqual(res["barriers"]["hits"][0]["id"], "B01-parity")
        self.assertEqual(self.search("窗口 下界")["attempts"]["hits"][0]["id"], "2026-12-01-cut-aaaa")

    def test_exact_id_goes_first(self):
        res = self.search("verify", sources=("catalog",))
        self.assertEqual(res["catalog"]["hits"][0]["id"], "verify")

    def test_more_query_words_matched_ranks_higher(self):
        res = self.search("bilinear Type II", sources=("attempts",))
        self.assertEqual(res["attempts"]["hits"][0]["id"], "2026-12-03-meta")

    def test_a_broken_source_does_not_hide_the_others(self):
        write(self.root, "docs/route_barriers_2026.json", "{not json")
        warnings = []
        res = K.run_search(self.root, "sieve", ("barriers", "catalog"), 5, warn=warnings.append)["sources"]
        self.assertEqual(res["barriers"]["hits"], [])
        self.assertTrue(res["catalog"]["hits"])
        self.assertTrue(any("barriers" in w for w in warnings))


class CliTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = make_repo(Path(self.tmp.name))
        self.addCleanup(self.tmp.cleanup)

    def run_main(self, *argv):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = K.main(["--root", str(self.root), *argv])
        return code, out.getvalue(), err.getvalue()

    def test_json_output_and_source_filter(self):
        code, out, _ = self.run_main("sieve", "--source", "catalog", "--source", "literature", "--json")
        self.assertEqual(code, 0)
        data = json.loads(out)
        self.assertEqual(list(data["sources"]), ["catalog", "literature"])
        self.assertEqual(data["sources"]["catalog"]["hits"][0]["trust"], "lean")

    def test_text_output_lists_sections_in_order(self):
        code, out, _ = self.run_main("sieve", *[a for s in NO_LEMMAS for a in ("--source", s)])
        self.assertEqual(code, 0)
        heads = [ln.split(":")[0] for ln in out.splitlines() if ln.startswith("== ")]
        self.assertEqual(heads, [f"== {s}" for s in NO_LEMMAS])
        self.assertIn("card: python scripts/kit_card.py FooSieveKit", out)
        self.assertNotIn("kit_card.py verify", out)  # only kits get a card line

    def test_no_hits_exits_1(self):
        code, _, _ = self.run_main("zzzzqqq", "--source", "catalog")
        self.assertEqual(code, 1)

    def test_check_attempts(self):
        self.assertEqual(self.run_main("--check-attempts")[0], 0)
        write(self.root, "docs/attempts/2026-12-09-bad.md", "---\noutcome: solved\n---\n# bad\n")
        code, out, _ = self.run_main("--check-attempts")
        self.assertEqual(code, 1)
        self.assertIn("docs/attempts/2026-12-09-bad.md", out)

    def test_needs_a_query(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            K.main(["--root", str(self.root)])


class LiveRepoTest(unittest.TestCase):
    """The real checkout: every source loads and answers, and attempt metadata is valid."""

    def test_every_source_answers_a_common_query(self):
        res = K.run_search(ROOT, "large sieve", K.SOURCES, 3, warn=self.fail)["sources"]
        for s in K.SOURCES:
            self.assertTrue(res[s]["hits"], s)

    def test_attempt_metadata_blocks_are_valid(self):
        self.assertEqual(K.check_attempts(ROOT), [])


if __name__ == "__main__":
    unittest.main()
