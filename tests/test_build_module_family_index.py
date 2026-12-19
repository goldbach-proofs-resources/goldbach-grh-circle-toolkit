from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "build_module_family_index.py"


class TestBuildModuleFamilyIndex(unittest.TestCase):
    def test_help(self):
        result = subprocess.run([sys.executable, str(SCRIPT), "--help"], capture_output=True)
        self.assertEqual(result.returncode, 0)
        self.assertIn(b"usage:", result.stdout)

    def test_navigation_output(self):
        with tempfile.TemporaryDirectory() as temp_dir:
            root = Path(temp_dir)

            kit_dir = root / "lean" / "GoldbachCircleToolkit"
            kit_dir.mkdir(parents=True)

            for name in (
                "BesselZetaKit",
                "CubicDemoKit",
                "BesselAlphaKit",
                "OtherKit",
            ):
                (kit_dir / f"{name}.lean").touch()
            result = subprocess.run(
                [sys.executable, str(SCRIPT)],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(
                result.stdout.splitlines(),
                [
                    "## Bessel",
                    "- [`BesselAlphaKit`](lean/GoldbachCircleToolkit/BesselAlphaKit.lean)",
                    "- [`BesselZetaKit`](lean/GoldbachCircleToolkit/BesselZetaKit.lean)",
                    "",
                    "## Cubic",
                    "- [`CubicDemoKit`](lean/GoldbachCircleToolkit/CubicDemoKit.lean)",
                    "",
                ],
            )

    def test_missing_source_directory(self):
        with tempfile.TemporaryDirectory() as temp_dir:
            result = subprocess.run(
                [sys.executable, "-X", "utf8", str(SCRIPT)],
                    cwd=temp_dir,
                    capture_output=True,
                    encoding="utf-8",
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn("找不到源码目录", result.stderr)

    def test_all_and_overlapping_prefixes(self):
        with tempfile.TemporaryDirectory() as temp_dir:
            kit = Path(temp_dir) / "lean" / "GoldbachCircleToolkit"
            kit.mkdir(parents=True)
            for stem in ("PrimeKit", "PrimeSumKit", "OtherKit"):
                (kit / (stem + ".lean")).touch()
            result = subprocess.run(
                [sys.executable, "-X", "utf8", str(SCRIPT), "--all",
                 "--prefix", "Prime", "--prefix", "PrimeSum"],
                cwd=temp_dir, capture_output=True, encoding="utf-8", check=True,
            )
            self.assertEqual(result.stdout.count(".lean)"), 3)
            self.assertIn("## PrimeSum\n- [`PrimeSumKit`]", result.stdout)
            self.assertIn("## 其他模块\n- [`OtherKit`]", result.stdout)

    def test_import_does_not_parse_arguments(self):
        result = subprocess.run(
            [sys.executable, "-c", "import scripts.build_module_family_index", "--unknown"],
            cwd=REPO_ROOT, capture_output=True, check=True,
        )
        self.assertEqual(result.stdout, b"")
