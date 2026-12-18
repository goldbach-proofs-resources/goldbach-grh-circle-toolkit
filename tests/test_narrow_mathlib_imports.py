"""Unit tests for scripts/narrow_mathlib_imports.py (stdlib unittest, offline)."""
from __future__ import annotations

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
for p in (str(ROOT), str(SCRIPTS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import check_tool_catalog as CTC  # noqa: E402
import narrow_mathlib_imports as NMI  # noqa: E402


FAKE_LEAN_STUB = """\
import os
import sys
from pathlib import Path

args = sys.argv[1:]
src_path = Path(args[-1])
src = src_path.read_text(encoding="utf-8")
if "#min_imports" in src:
    print("import Init.Core")
    print("import Mathlib.Data.Nat.Basic")
    print("import Mathlib.Algebra.BigOperators.Group.Finset.Basic")
    print("import Mathlib.Data.Nat.Basic")
    sys.exit(0)
if "REQUIRE_GATE5_FLAGS" in src:
    if "-DautoImplicit=false" not in args or "-DrelaxedAutoImplicit=false" not in args or "-R" not in args:
        print(f"error: missing Gate-5 flags in {args!r}", file=sys.stderr)
        sys.exit(1)
if "FAIL_VERIFY" in src:
    print("error: synthetic verify failure", file=sys.stderr)
    sys.exit(1)
sys.exit(0)
"""


class NarrowMathlibImportsTest(unittest.TestCase):
    def test_parse_min_imports_filters_core_and_deduplicates(self) -> None:
        raw = (
            "info: Foo.lean:20:0: try this:\n"
            "import Init.Data.Nat.Basic\n"
            "import Lean.Elab\n"
            "import ImportGraph.Imports\n"
            "import Mathlib.Data.Nat.Prime.Basic\n"
            "import Mathlib.Data.Nat.Basic\n"
            "import Mathlib.Data.Nat.Basic\n"
        )
        self.assertEqual(
            NMI.parse_min_imports_output(raw),
            ["Mathlib.Data.Nat.Basic", "Mathlib.Data.Nat.Prime.Basic"],
        )

    def test_replace_import_header_preserves_comments_and_body(self) -> None:
        src = (
            "/- Header comment\n"
            "import Ghost.Ignored\n"
            "-/\n"
            "-- line comment\n"
            "import Mathlib\n"
            "import GoldbachCircleToolkit.FooKit\n"
            "\n"
            "theorem demo : True := trivial\n"
        )
        out = NMI.replace_import_header(
            src,
            ["GoldbachCircleToolkit.FooKit", "Mathlib.Data.Nat.Basic"],
        )
        self.assertIn("/- Header comment\nimport Ghost.Ignored\n-/\n-- line comment\n", out)
        self.assertIn(
            "import GoldbachCircleToolkit.FooKit\nimport Mathlib.Data.Nat.Basic\n\ntheorem demo : True := trivial\n",
            out,
        )
        self.assertNotIn("import Mathlib\n", out)

    def test_audit_live_repository_ranks_candidates(self) -> None:
        report = NMI.audit_tier1_imports(ROOT)
        self.assertGreater(report["total_modules"], 100)
        self.assertGreater(report["monolithic_mathlib_count"], 0)
        self.assertEqual(
            report["monolithic_mathlib_count"] + report["targeted_count"],
            report["total_modules"],
        )
        cands = report["candidates"]
        self.assertEqual(len(cands), report["monolithic_mathlib_count"])
        keys = [(len(c["monolithic_local_deps"]), c["local_dep_count"], c["lines"], c["id"]) for c in cands]
        self.assertEqual(keys, sorted(keys))

    def test_build_lean_invocation_uses_lean_project_and_build_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            tk = base / "toolkit"
            (tk / "lean").mkdir(parents=True)
            proj = base / "upstream" / "lean"
            proj.mkdir(parents=True)
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")
            extra_build = base / "kit_build"
            extra_build.mkdir()

            with mock.patch.object(NMI.LP, "lake_lean_path", return_value="/fake/mathlib"):
                cmd, env, cwd = NMI.build_lean_invocation(
                    root=tk,
                    project=base / "upstream",
                    build_dirs=[extra_build],
                )
            self.assertEqual(cmd, ["lean"])
            self.assertEqual(cwd, proj.resolve())
            self.assertEqual(env["ELAN_TOOLCHAIN"], "leanprover/lean4:v4.36.0")
            parts = env["LEAN_PATH"].split(os.pathsep)
            self.assertEqual(parts[0], str(extra_build.resolve()))
            self.assertEqual(parts[1], str((tk / "lean").resolve()))
            self.assertEqual(parts[2], "/fake/mathlib")

    def test_narrow_missing_project_returns_clear_error(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            kit_dir = root / "lean" / "GoldbachCircleToolkit"
            kit_dir.mkdir(parents=True)
            kit = kit_dir / "NoProjKit.lean"
            kit.write_text("import Mathlib\ntheorem t : True := trivial\n", encoding="utf-8", newline="\n")
            res = NMI.narrow_file(kit, root=root)
            self.assertEqual(res["status"], "PROBE_FAILED")
            self.assertIn("--project", "\n".join(res["stderr_tail"]))

    def test_narrow_dry_run_gate5_flags_apply_and_catalog_sync(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            kit_dir = root / "lean" / "GoldbachCircleToolkit"
            shard_dir = root / "docs" / "catalog.d"
            kit_dir.mkdir(parents=True)
            shard_dir.mkdir(parents=True)

            stub = root / "fake_lean.py"
            stub.write_text(FAKE_LEAN_STUB, encoding="utf-8", newline="\n")
            lean_cmd = [sys.executable, str(stub)]

            kit = kit_dir / "DemoKit.lean"
            kit.write_text(
                "import Mathlib\n-- REQUIRE_GATE5_FLAGS\ntheorem demo : True := trivial\n",
                encoding="utf-8",
                newline="\n",
            )
            shard = shard_dir / "DemoKit.json"
            shard.write_text(
                json.dumps(
                    {
                        "id": "DemoKit",
                        "kind": "lean",
                        "stage": "verify",
                        "summary": "demo kit",
                        "path": "lean/GoldbachCircleToolkit/DemoKit.lean",
                        "import": "GoldbachCircleToolkit.DemoKit",
                        "imports": ["Mathlib"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )

            # 1. Dry-run verifies with Gate-5 flags without mutating disk.
            res_dry = NMI.narrow_file(kit, root=root, lean_cmd=lean_cmd, apply=False)
            self.assertEqual(res_dry["status"], "VERIFIED_DRY_RUN")
            self.assertEqual(
                res_dry["new_imports"],
                ["Mathlib.Algebra.BigOperators.Group.Finset.Basic", "Mathlib.Data.Nat.Basic"],
            )
            self.assertIn("import Mathlib\n", kit.read_text(encoding="utf-8"))

            # 2. Failed verify must NOT mutate disk even with apply=True.
            bad_kit = kit_dir / "BadKit.lean"
            bad_kit.write_text("import Mathlib\n-- FAIL_VERIFY\ntheorem bad : True := trivial\n", encoding="utf-8", newline="\n")
            res_bad = NMI.narrow_file(bad_kit, root=root, lean_cmd=lean_cmd, apply=True)
            self.assertEqual(res_bad["status"], "VERIFY_FAILED")
            self.assertIn("import Mathlib\n", bad_kit.read_text(encoding="utf-8"))

            # 3. Apply + update_catalog rewrites file and syncs docs/catalog.d shard.
            res_apply = NMI.narrow_file(kit, root=root, lean_cmd=lean_cmd, apply=True, update_catalog=True)
            self.assertEqual(res_apply["status"], "APPLIED")
            self.assertEqual(res_apply["updated_catalog_shard"], "docs/catalog.d/DemoKit.json")
            self.assertEqual(
                CTC.parse_lean_imports(kit.read_text(encoding="utf-8")),
                ["Mathlib.Algebra.BigOperators.Group.Finset.Basic", "Mathlib.Data.Nat.Basic"],
            )
            shard_obj = json.loads(shard.read_text(encoding="utf-8"))
            self.assertEqual(
                shard_obj["imports"],
                ["Mathlib.Algebra.BigOperators.Group.Finset.Basic", "Mathlib.Data.Nat.Basic"],
            )

            # 4. Legacy monolith docs/tool_catalog.json fallback + warning for uncatalogued files.
            legacy_kit = kit_dir / "LegacyKit.lean"
            legacy_kit.write_text("import Mathlib\ntheorem legacy : True := trivial\n", encoding="utf-8", newline="\n")
            monolith = root / "docs" / "tool_catalog.json"
            monolith.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "entries": [
                            {
                                "id": "LegacyKit",
                                "kind": "lean",
                                "stage": "verify",
                                "summary": "legacy kit",
                                "path": "lean/GoldbachCircleToolkit/LegacyKit.lean",
                                "import": "GoldbachCircleToolkit.LegacyKit",
                                "imports": ["Mathlib"],
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )
            res_legacy = NMI.narrow_file(legacy_kit, root=root, lean_cmd=lean_cmd, apply=True, update_catalog=True)
            self.assertEqual(res_legacy["status"], "APPLIED")
            self.assertEqual(res_legacy["updated_catalog_shard"], "docs/tool_catalog.json")
            mono_obj = json.loads(monolith.read_text(encoding="utf-8"))
            self.assertEqual(
                mono_obj["entries"][0]["imports"],
                ["Mathlib.Algebra.BigOperators.Group.Finset.Basic", "Mathlib.Data.Nat.Basic"],
            )

            orphan_kit = kit_dir / "OrphanKit.lean"
            orphan_kit.write_text("import Mathlib\ntheorem orphan : True := trivial\n", encoding="utf-8", newline="\n")
            res_orphan = NMI.narrow_file(orphan_kit, root=root, lean_cmd=lean_cmd, apply=True, update_catalog=True)
            self.assertEqual(res_orphan["status"], "APPLIED")
            self.assertIsNone(res_orphan["updated_catalog_shard"])
            self.assertIn("no catalog entry found", res_orphan["catalog_warning"])


if __name__ == "__main__":
    unittest.main()
