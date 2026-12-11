"""Exercise actual child encoding and tool lookup without Lean or network access."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import lean_project, windows_env_probe


class LeanPathEncodingTests(unittest.TestCase):
    def query_with_real_python(self, root, env, cache):
        run_child = subprocess.check_output

        def skip_lake_launcher(command, **kwargs):
            self.assertEqual(command[:2], ["lake", "env"])
            # Only Lake is simulated; execute the helper's actual Python query
            # with its actual environment and output decoding options.
            return run_child(command[2:], **kwargs)

        with mock.patch.object(lean_project.subprocess, "check_output", side_effect=skip_lake_launcher):
            return lean_project.lake_lean_path(root, env, "lake", cache, write_cache=True)

    def test_legacy_encoded_child_preserves_non_ascii_library_paths(self):
        for encoding, folder in (("cp1252", "café"), ("cp936", "中文库")):
            with self.subTest(encoding=encoding), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                library = root / folder
                library.mkdir()
                cache = root / "lean-path.txt"
                env = dict(os.environ, PYTHONIOENCODING=encoding, LEAN_PATH=str(library))
                snapshot = env.copy()
                actual = self.query_with_real_python(root, env, cache)
                self.assertEqual(actual, str(library))
                self.assertTrue(Path(actual).is_dir())
                self.assertEqual(cache.read_bytes(), str(library).encode("utf-8"))
                self.assertEqual(env, snapshot)

    def test_child_can_emit_paths_not_representable_in_ambient_encoding(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            expected = os.pathsep.join(str(root / part) for part in ("中文库", "café", "space dir"))
            env = dict(os.environ, PYTHONIOENCODING="cp1252", LEAN_PATH=expected)
            actual = self.query_with_real_python(root, env, root / "lean-path.txt")
            self.assertEqual(actual, expected)

    def test_invalid_child_output_does_not_overwrite_existing_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache = root / "lean-path.txt"
            cache.write_bytes(b"preserve-existing-cache")
            run_child = subprocess.check_output

            def invalid_child(command, **kwargs):
                return run_child([sys.executable, "-c",
                                  "import sys; sys.stdout.buffer.write(bytes([255]))"], **kwargs)

            with mock.patch.object(lean_project.subprocess, "check_output", side_effect=invalid_child):
                with self.assertRaises(UnicodeDecodeError):
                    lean_project.lake_lean_path(root, dict(os.environ), "lake", cache,
                                                read_cache=False, write_cache=True)
            self.assertEqual(cache.read_bytes(), b"preserve-existing-cache")


class ProbePathLookupTests(unittest.TestCase):
    def make_tools(self, directory):
        directory.mkdir()
        for name in ("lake", "git"):
            tool = directory / (name + (".exe" if os.name == "nt" else ""))
            tool.write_bytes(b"offline lookup fixture")
            tool.chmod(0o755)

    def tool_checks(self, report):
        return {row["id"]: row for row in report["checks"] if row["id"] in ("lake", "git")}

    def test_supplied_path_finds_tools_missing_from_ambient_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools, empty = root / "tools", root / "empty"
            self.make_tools(tools)
            empty.mkdir()
            env = {"PATH": str(tools)}
            with mock.patch.dict(os.environ, {"PATH": str(empty)}):
                report = windows_env_probe.probe(env=env, home=root, encoding="utf-8")
            for name, check in self.tool_checks(report).items():
                self.assertTrue(check["ok"], check)
                self.assertEqual(Path(check["detail"]).parent, tools)
            self.assertEqual(env, {"PATH": str(tools)})

    def test_supplied_empty_or_missing_tool_path_does_not_use_ambient_tools(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools, empty = root / "tools", root / "empty"
            self.make_tools(tools)
            empty.mkdir()
            for path in (str(empty), ""):
                with self.subTest(path=path), mock.patch.dict(os.environ, {"PATH": str(tools)}):
                    report = windows_env_probe.probe(env={"PATH": path}, home=root, encoding="utf-8")
                self.assertTrue(all(not check["ok"] for check in self.tool_checks(report).values()))

    def test_default_probe_still_uses_ambient_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools = root / "tools"
            self.make_tools(tools)
            with mock.patch.dict(os.environ, {"PATH": str(tools)}):
                report = windows_env_probe.probe(home=root, encoding="utf-8")
            self.assertTrue(all(check["ok"] for check in self.tool_checks(report).values()))


if __name__ == "__main__":
    unittest.main()
