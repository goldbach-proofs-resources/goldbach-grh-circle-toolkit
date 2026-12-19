"""Tests for scripts/kit_card.py (stdlib unittest, offline)."""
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

from scripts import kit_card as K  # noqa: E402

FOO = """import Mathlib.Data.Nat.Basic

/-!
# Foo bounds

A tiny kit for tests.

Second paragraph.
-/

namespace GoldbachCircleToolkit.Foo

/-- Double of a number. -/
def double (n : ℕ) : ℕ := 2 * n

/-- Doubling is monotone. -/
@[simp]
theorem double_le (m n : ℕ) (h : m ≤ n) : double m ≤ double n := by
  unfold double
  omega

/- an ordinary comment, not a docstring -/
theorem double_exists (n : ℕ) : ∃ f : ℕ → ℕ, f n = double n := ⟨double, rfl⟩

theorem helper_unused : True := trivial

end GoldbachCircleToolkit.Foo
"""

BAR = """import GoldbachCircleToolkit.FooKit

namespace GoldbachCircleToolkit.Bar

/-- Uses the Foo kit. -/
theorem bar (n : ℕ) : GoldbachCircleToolkit.Foo.double n ≤ GoldbachCircleToolkit.Foo.double (n + 1) :=
  GoldbachCircleToolkit.Foo.double_le n (n + 1) (Nat.le_succ n)

end GoldbachCircleToolkit.Bar
"""

DEMO = """import GoldbachCircleToolkit.FooKit

open GoldbachCircleToolkit.Foo

namespace GoldbachCircleToolkit.FooDemo

/-- Doubling 2 and 3. -/
theorem fooDemo : double 2 ≤ double 3 := double_le 2 3 (by decide)

end GoldbachCircleToolkit.FooDemo
"""


def write(root: Path, rel: str, payload) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(payload if isinstance(payload, str) else json.dumps(payload), encoding="utf-8")


def make_repo(root: Path) -> Path:
    write(root, "lean/GoldbachCircleToolkit/FooKit.lean", FOO)
    write(root, "lean/GoldbachCircleToolkit/BarKit.lean", BAR)
    write(root, "lean/Examples/FooKitDemo.lean", DEMO)
    write(root, "docs/tool_catalog.json", {"schema_version": 1, "entries": []})
    write(root, "docs/catalog.d/FooKit.json", {
        "id": "FooKit", "kind": "lean", "stage": "combinatorics", "summary": "doubling bounds",
        "path": "lean/GoldbachCircleToolkit/FooKit.lean", "import": "GoldbachCircleToolkit.FooKit",
        "imports": ["Mathlib.Data.Nat.Basic"],
        "symbols": ["double", "GoldbachCircleToolkit.Foo.double_le", "double_exists", "fooDemo", "no_such_thing"]})
    write(root, "docs/catalog.d/BarKit.json", {
        "id": "BarKit", "kind": "lean", "stage": "combinatorics", "summary": "uses Foo",
        "path": "lean/GoldbachCircleToolkit/BarKit.lean", "import": "GoldbachCircleToolkit.BarKit",
        "imports": ["GoldbachCircleToolkit.FooKit"], "symbols": ["bar"]})
    write(root, "docs/attribution.d/FooKit.md", "# FooKit\n")
    write(root, "docs/attempts/2026-12-01-foo.md", "# Foo attempt\n\nWe tried FooKit and stopped.\n")
    return root


class HelperTest(unittest.TestCase):
    def test_docstring_skips_attributes_and_blank_lines(self):
        lines = FOO.splitlines()
        line = next(i for i, ln in enumerate(lines, 1) if ln.startswith("theorem double_le"))
        self.assertEqual(K.docstring_before(lines, line), "Doubling is monotone.")

    def test_ordinary_comment_is_not_a_docstring(self):
        lines = FOO.splitlines()
        line = next(i for i, ln in enumerate(lines, 1) if ln.startswith("theorem double_exists"))
        self.assertEqual(K.docstring_before(lines, line), "")
        line = next(i for i, ln in enumerate(lines, 1) if ln.startswith("theorem helper_unused"))
        self.assertEqual(K.docstring_before(lines, line), "")

    def test_uses_need_code_and_a_resolvable_name(self):
        names = ["Ns.Kit.energy", "Ns.Kit.energy_nonneg"]
        self.assertEqual(K.uses_of("Ns.Kit.energy_nonneg s f", names, "Ex.demo", set()), ["energy_nonneg"])
        self.assertEqual(K.uses_of("Kit.energy s f", names, "Ex.demo", set()), ["energy"])
        # bare names count only where they resolve
        self.assertEqual(K.uses_of("energy s f", names, "Ex.demo", set()), [])
        self.assertEqual(K.uses_of("energy s f", names, "Ex.demo", {"Ns.Kit"}), ["energy"])
        self.assertEqual(K.uses_of("energy s f", names, "Ns.Kit.demo", set()), ["energy"])
        # part of a longer identifier is not a use
        self.assertEqual(K.uses_of("Other.card_mul_energy", names, "Ex.demo", {"Ns.Kit"}), [])

    def test_module_heading(self):
        self.assertEqual(K.module_heading(FOO.splitlines()), ("Foo bounds", "A tiny kit for tests."))
        self.assertEqual(K.module_heading(["theorem t : True := trivial"]), ("", ""))

    def test_split_statement(self):
        self.assertEqual(K.split_statement("(m n : ℕ) (h : m ≤ n) : double m ≤ double n"),
                         (["m ≤ n"], "double m ≤ double n"))
        self.assertEqual(K.split_statement("(hq : 0 < q) : 0 < q → q ≠ 0 → True"),
                         (["0 < q", "0 < q", "q ≠ 0"], "True"))

    def test_arrow_inside_a_binder_type_stays_in_the_conclusion(self):
        hyps, concl = K.split_statement("(hq : 0 < q) : A ↔ ∃ w : ℕ → ℤ, w 0 = 1")
        self.assertEqual(hyps, ["0 < q"])
        self.assertEqual(concl, "A ↔ ∃ w : ℕ → ℤ, w 0 = 1")


class CardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.root = make_repo(Path(cls.tmp.name))
        cls.repo = K.Repo(cls.root, K.load_index(cls.root), K.load_kits(cls.root))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def card(self, kit="FooKit", **kw):
        return K.build_card(self.repo, kit, **kw)

    def test_main_declarations_come_from_catalog_symbols(self):
        c = self.card()
        self.assertEqual([K.short(m["name"]) for m in c["main"]], ["double", "double_le", "double_exists", "fooDemo"])
        self.assertEqual(c["missing_symbols"], ["no_such_thing"])
        double_le = c["main"][1]
        self.assertEqual(double_le["needs"], ["m ≤ n"])
        self.assertEqual(double_le["gives"], "double m ≤ double n")
        self.assertEqual(double_le["docstring"], "Doubling is monotone.")
        self.assertEqual(double_le["path"], "lean/GoldbachCircleToolkit/FooKit.lean:18")
        self.assertEqual(c["main"][0]["signature"], "(n : ℕ) : ℕ")
        self.assertEqual([K.short(o["name"]) for o in c["others"]], ["helper_unused"])

    def test_header_examples_dependencies_and_plan(self):
        c = self.card()
        self.assertEqual((c["heading"], c["intro"], c["tier"]), ("Foo bounds", "A tiny kit for tests.", 1))
        self.assertEqual(len(c["examples"]), 1)
        ex = c["examples"][0]
        self.assertEqual((K.short(ex["name"]), ex["docstring"]), ("fooDemo", "Doubling 2 and 3."))
        self.assertEqual(ex["uses"], ["double", "double_le"])
        self.assertEqual(c["used_by"], ["GoldbachCircleToolkit.BarKit"])
        self.assertEqual(c["imports_toolkit"], [])
        self.assertEqual(c["fragment_order"], ["FooKit"])
        self.assertEqual(self.card("BarKit")["fragment_order"], ["FooKit", "BarKit"])
        self.assertEqual(self.card("BarKit")["imports_toolkit"], ["GoldbachCircleToolkit.FooKit"])
        self.assertEqual(c["attribution"], "docs/attribution.d/FooKit.md")

    def test_all_shows_every_declaration_in_full(self):
        others = self.card(show_all=True)["others"]
        self.assertEqual(others[0]["gives"], "True")

    def test_resolve_by_id_module_or_declaration(self):
        self.assertEqual(self.repo.resolve("fookit"), ("FooKit", None))
        self.assertEqual(self.repo.resolve("GoldbachCircleToolkit.FooKit"), ("FooKit", None))
        self.assertEqual(self.repo.resolve("helper_unused"), ("FooKit", "GoldbachCircleToolkit.Foo.helper_unused"))
        with self.assertRaises(K.CardError):
            self.repo.resolve("nothing_here")

    def test_a_focused_declaration_goes_first(self):
        c = self.card(focus="GoldbachCircleToolkit.Foo.helper_unused")
        self.assertEqual(K.short(c["main"][0]["name"]), "helper_unused")

    def test_check_symbols(self):
        self.assertEqual(K.check_symbols(self.repo), ["FooKit: symbol 'no_such_thing' matches no declaration"])

    def test_text_output(self):
        text = K.format_card(self.card())
        for part in ("# FooKit  [lean, Tier 1; stage combinatorics]", "import GoldbachCircleToolkit.FooKit",
                     "needs:", "     - m ≤ n", "gives: double m ≤ double n", "uses: double, double_le",
                     "imported by 1 module(s): GoldbachCircleToolkit.BarKit", '["FooKit"]',
                     "catalog symbols with no matching declaration: no_such_thing"):
            self.assertIn(part, text)

    def test_cli(self):
        def run(*argv):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = K.main(["--root", str(self.root), *argv])
            return code, out.getvalue(), err.getvalue()

        code, out, _ = run("FooKit", "--json")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)["id"], "FooKit")
        self.assertEqual(run("nothing_here")[0], 2)
        code, out, _ = run("--check-symbols")
        self.assertEqual(code, 1)
        self.assertIn("no_such_thing", out)


class LiveRepoTest(unittest.TestCase):
    def test_a_real_kit(self):
        repo = K.Repo(ROOT, K.load_index(ROOT), K.load_kits(ROOT))
        kit_id, focus = repo.resolve("GoldbachCircleToolkit.TaylorClassBound.class_bound")
        self.assertEqual(kit_id, "TaylorClassBoundKit")
        card = K.build_card(repo, kit_id, focus)
        main = {K.short(m["name"]): m for m in card["main"]}
        self.assertEqual(len(main["class_bound"]["needs"]), 3)
        self.assertTrue(card["examples"])
        self.assertEqual(card["fragment_order"], ["TaylorClassBoundKit"])


if __name__ == "__main__":
    unittest.main()
