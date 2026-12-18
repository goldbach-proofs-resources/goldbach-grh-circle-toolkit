"""Offline CLI tests; set IMPORT_PREFIX_TEST_LEAN to run the pinned frontend comparisons."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts" / "import_prefix_cache.py"
PINNED_LEAN = os.environ.get("IMPORT_PREFIX_TEST_LEAN")
BASE = "import Init.Data.Nat.Basic\n"
SHARED = BASE + "import Example.Shared\n"


def write_source(root: Path, module: str, text: str) -> None:
    path = root.joinpath(*module.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def cli(src: Path, out: Path, modules: list[str], lean: str = "lean") -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(CLI), "--lean", lean, "--source-root", str(src), "--out", str(out), *modules],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


class InputTests(unittest.TestCase):
    def test_rejects_invalid_names_missing_files_and_duplicates(self):
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp)
            write_source(src, "Example.Valid", BASE)
            for modules, message in [
                (["../Escapes"], "invalid portable module name"),
                (["Example..Valid"], "invalid portable module name"),
                (["Example.Missing"], "missing source"),
                (["Example.Valid", "Example.Valid"], "duplicate"),
            ]:
                with self.subTest(modules=modules):
                    result = cli(src, src / "out", modules)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(message, result.stderr)
                    self.assertFalse((src / "out").exists())

    def test_existing_destination_is_preserved(self):
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp)
            out = src / "out"
            out.mkdir()
            (out / "keep").write_bytes(b"keep")
            result = cli(src, out, ["Example.Valid"])
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual((out / "keep").read_bytes(), b"keep")


@unittest.skipUnless(PINNED_LEAN, "set IMPORT_PREFIX_TEST_LEAN to the Lean 4.36.0 executable")
class FrontendTests(unittest.TestCase):
    def test_branch_scope_and_stock_artifacts(self):
        sources = {
            "Example.Shared": BASE + "def seed : Nat := 3\n",
            "Example.Left": SHARED + "private def key := seed + 1\ntheorem leftKey : key = 4 := rfl\n",
            "Example.Right": SHARED + "#check_failure leftKey\nprivate def key := seed + 2\ntheorem rightKey : key = 5 := rfl\n",
            "Example.LeftView": BASE + "import Example.Left\n#check_failure rightKey\ntheorem leftView : 3+1 = 4 := leftKey\n",
            "Example.RightView": BASE + "import Example.Right\n#check_failure leftKey\n#check_failure leftView\ntheorem rightView : 3+2 = 5 := rightKey\n",
            "Example.Consumer": "import Example.LeftView\n#check_failure rightView\nexample := leftKey\ntheorem consumer : 3+1 = 4 := leftView\n",
        }
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp) / "src"
            cached = Path(temp) / "cached"
            stock = Path(temp) / "stock"
            (stock / "Example").mkdir(parents=True)
            for module, text in sources.items():
                write_source(src, module, text)
            result = cli(src, cached, list(sources), PINNED_LEAN)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertRegex(result.stdout, r"Example\.Right: [1-9]\d*/\d+ prefix hits")
            for module in sources:
                rel = module.replace(".", "/")
                ref = subprocess.run(
                    [PINNED_LEAN, "-j1", "-o", str(stock / (rel + ".olean")), rel + ".lean"],
                    cwd=src, env={**os.environ, "LEAN_PATH": str(stock)},
                    capture_output=True, text=True, encoding="utf-8", errors="replace",
                )
                self.assertEqual(ref.returncode, 0, ref.stdout + ref.stderr)
                self.assertEqual((stock / (rel + ".olean")).read_bytes(),
                                 (cached / (rel + ".olean")).read_bytes(), module)
            write_source(src, "Audit", "import Example.Consumer\nimport Example.RightView\n"
                         "#print axioms consumer\n#print axioms rightView\n")
            audit = subprocess.run(
                [PINNED_LEAN, "-j1", "Audit.lean"], cwd=src, env={**os.environ, "LEAN_PATH": str(cached)},
                capture_output=True, text=True, encoding="utf-8", errors="replace",
            )
            self.assertEqual(audit.returncode, 0, audit.stdout + audit.stderr)
            self.assertIn("'consumer' does not depend on any axioms", audit.stdout)
            self.assertIn("'rightView' does not depend on any axioms", audit.stdout)

    def test_invalid_proof_discards_the_batch(self):
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp) / "src"
            out = Path(temp) / "out"
            write_source(src, "Example.Shared", BASE + "def seed := 3\n")
            write_source(src, "Example.Broken", SHARED + "theorem invalid : False := True.intro\n")
            result = cli(src, out, ["Example.Shared", "Example.Broken"], PINNED_LEAN)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Type mismatch", result.stdout + result.stderr)
            self.assertFalse(out.exists())

    def test_rejects_forward_reference(self):
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp) / "src"
            out = Path(temp) / "out"
            write_source(src, "Example.Future", BASE)
            write_source(src, "Example.Early", "import Example.Future\n")
            result = cli(src, out, ["Example.Early", "Example.Future"], PINNED_LEAN)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("before it has been built", result.stdout + result.stderr)
            self.assertFalse(out.exists())

    def test_rejects_module_header(self):
        with tempfile.TemporaryDirectory() as temp:
            src = Path(temp) / "src"
            out = Path(temp) / "out"
            write_source(src, "Example.New", "module\npublic import Init\n")
            result = cli(src, out, ["Example.New"], PINNED_LEAN)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unsupported module header", result.stdout + result.stderr)
            self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
