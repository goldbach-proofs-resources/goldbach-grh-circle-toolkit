from __future__ import annotations
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
REPO_ROOT = Path(__file__).resolve().parents[1]
class TestBuildModuleFamilyIndex(unittest.TestCase):
    def test_help(self):
        result = subprocess.run([ sys.executable,str(REPO_ROOT / "scripts" / "build_module_family_index.py"),"--help",],capture_output=True,)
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
                [sys.executable, str(REPO_ROOT / "scripts" / "build_module_family_index.py")],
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
                [sys.executable,
                    "-X", "utf8",
                    str(REPO_ROOT / "scripts" / "build_module_family_index.py"),],
                    cwd=temp_dir,
                    capture_output=True,
                    encoding="utf-8",
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn("找不到源码目录", result.stderr)