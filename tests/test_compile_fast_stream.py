"""Tests for compile_fast's opt-in, single-pass Lean diagnostics."""
from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import compile_fast as cli


def diagnostic(severity="error", **kwargs):
    msg = dict(severity=severity, pos={"line": 3, "column": 0}, fileName="Draft.lean",
               data="Type mismatch\n  α")
    return json.dumps({**msg, **kwargs}, ensure_ascii=False) + "\n"


class RecordingStream(io.StringIO):
    def flush(self):
        self.visible = self.getvalue()
        super().flush()


class StreamDiagnostics(unittest.TestCase):
    def test_first_real_error_is_flushed_before_later_messages_and_wait(self):
        out, err = RecordingStream(), RecordingStream()
        before = ["not JSON\n", "null\n", "[]\n", diagnostic("warning"), diagnostic("information"),
                  diagnostic(pos=None), diagnostic(pos={"line": True, "column": -1}),
                  diagnostic(data=" "), diagnostic(data=["not text"])]
        first, last = diagnostic(), diagnostic(data="later")

        def lines():
            yield from before
            self.assertEqual(err.getvalue(), "")
            yield first
            self.assertTrue(out.visible.endswith(first))
            self.assertEqual(err.visible, "[compile_fast] first_error_seconds=0.250000\n")
            yield last
            yield "trailing output"

        with (
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
            mock.patch.object(cli.time, "perf_counter", side_effect=[5.25, 6.5]),
            mock.patch.object(cli.shutil, "which", return_value=None),
            mock.patch.object(cli.subprocess, "Popen") as launch,
        ):
            proc = launch.return_value.__enter__.return_value
            proc.stdout = lines()
            proc.wait.return_value = 7
            code = cli._stream_diagnostics(["lean", "--json"], Path("."), {}, 5)
        self.assertEqual(code, 7)
        launch.assert_called_once()
        self.assertEqual(launch.call_args.args[0], ["lean", "--json"])
        self.assertEqual(launch.call_args.kwargs["stdout"], subprocess.PIPE)
        self.assertIsNone(launch.call_args.kwargs.get("stderr"))
        proc.wait.assert_called_once()
        self.assertEqual(out.getvalue(), "".join(before) + first + last + "trailing output")
        self.assertEqual(err.getvalue(), "[compile_fast] first_error_seconds=0.250000\n"
                                        "[compile_fast] elapsed_seconds=1.500000\n")

    def test_no_error_timestamp_on_success_or_unlocated_failure(self):
        for code in (0, 1):
            out, err = io.StringIO(), io.StringIO()
            with (
                self.subTest(code=code),
                contextlib.redirect_stdout(out),
                contextlib.redirect_stderr(err),
                mock.patch.object(cli.sys, "platform", "linux"),
                mock.patch.object(cli.shutil, "which", return_value="/usr/bin/stdbuf"),
                mock.patch.object(cli.subprocess, "Popen") as launch,
            ):
                proc = launch.return_value.__enter__.return_value
                proc.stdout = iter([diagnostic("warning"), "error: not a located Lean diagnostic\n"])
                proc.wait.return_value = code
                self.assertEqual(cli._stream_diagnostics(["lean"], Path("."), {}, 0), code)
                self.assertEqual(launch.call_args.args[0], ["/usr/bin/stdbuf", "-oL", "lean"])
                self.assertNotIn("first_error_seconds", err.getvalue())
                self.assertIn("elapsed_seconds=", err.getvalue())

    def test_cli_preserves_root_output_and_extra_arguments_and_uses_one_json_flag(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            src, dest = root / "Draft.lean", root / "build" / "Draft.olean"
            for extra in ([], ["--json"]):
                argv = ["compile_fast.py", str(src), "--repo", str(root), "--stream-diagnostics",
                        "--root", str(root), "--olean-out", str(dest), "--", *extra, "-j2"]
                out = io.StringIO()
                with (
                    self.subTest(extra=extra),
                    contextlib.redirect_stdout(out),
                    mock.patch.object(sys, "argv", argv),
                    mock.patch.object(cli, "project_env", return_value={}),
                    mock.patch.object(cli, "find_exe", side_effect=lambda name, _: name),
                    mock.patch.object(cli, "lake_lean_path", return_value=""),
                    mock.patch.object(cli, "_stream_diagnostics", return_value=3) as relay,
                    mock.patch.object(cli.subprocess, "run", side_effect=AssertionError("second run")),
                ):
                    self.assertEqual(cli.main(), 3)
                relay.assert_called_once()
                cmd, cwd, _, _ = relay.call_args.args
                self.assertEqual(cmd, ["lean", "-R", str(root), "-o", str(dest), "--json", "-j2", str(src)])
                self.assertEqual(cwd, root / "lean")
                self.assertTrue(dest.parent.exists())
                self.assertIn("Exit code: 3", out.getvalue())
