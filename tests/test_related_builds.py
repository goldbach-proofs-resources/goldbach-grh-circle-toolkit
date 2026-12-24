"""Exercise the advisory dependency scheduler without launching Lean."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import ci_pr_gate as gate


def module(name):
    return "GoldbachCircleToolkit." + name


def pair(name, new="New"):
    return dict(new=f"{new}.from{name}", new_module=module(new),
                old=f"{name}.source", old_module=module(name))


class RelatedBuilds(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.plan = []
        self.compiled = [module("Existing"), module("New")]
        self.add("Existing")
        self.add("New")

    def add(self, name, source=""):
        path = self.root.joinpath(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if source is not None:
            path.write_text(source, encoding="utf-8", newline="\n")
        self.plan.append((module(name), path))

    def prepare(self, pairs, run, *, env=None, end=float("inf")):
        with patch.object(gate.subprocess, "run", side_effect=run):
            return gate._prepare_related_modules(
                pairs, self.plan, self.compiled, self.root, self.root, "lean", self.root, env or {}, end,
            )

    def test_shared_closure_bounded_overlap_and_ordered_results(self):
        self.add("Deep.Common")
        self.add("Unused")
        self.add("Left", "/- import GoldbachCircleToolkit.Unused -/\n"
                         "public import GoldbachCircleToolkit.Existing GoldbachCircleToolkit.Deep.Common")
        self.add("Right", "import GoldbachCircleToolkit.Deep.Common")
        self.add("Third", "import GoldbachCircleToolkit.Right")
        pairs = [pair("Left"), pair("Right"), pair("Third"), pair("Left"), pair("Existing")]
        left_started, third_done = threading.Event(), threading.Event()
        calls, done = [], []
        lock = threading.Lock()

        def run(cmd, **kwargs):
            name = Path(cmd[-1]).stem
            with lock:
                calls.append(name)
                self.assertLessEqual(len(calls) - len(done), 2)
                if name in ("Left", "Right"):
                    self.assertIn("Common", done)
                if name == "Third":
                    self.assertIn("Right", done)
            if name == "Left":
                left_started.set()
                self.assertTrue(third_done.wait(5))
            if name == "Right":
                self.assertTrue(left_started.wait(5))
            with lock:
                done.append(name)
            if name == "Third":
                third_done.set()
            return subprocess.CompletedProcess(cmd, 0)

        self.assertEqual(self.prepare(pairs, run), (pairs, []))
        self.assertEqual(done, ["Common", "Right", "Third", "Left"])
        self.assertEqual(self.compiled, [module("Existing"), module("New")])

    def test_only_dependent_pairs_are_skipped_and_notes_keep_input_order(self):
        self.add("Bad")
        self.add("NeedsBad", "import GoldbachCircleToolkit.Bad")
        self.add("Late")
        self.add("Absent", None)
        self.add("CannotStart")
        self.add("Independent")
        calls = []

        def run(cmd, **kwargs):
            name = Path(cmd[-1]).stem
            calls.append(name)
            if name == "Late":
                raise subprocess.TimeoutExpired(cmd, kwargs["timeout"])
            if name == "CannotStart":
                raise OSError("launch failed")
            return subprocess.CompletedProcess(cmd, int(name == "Bad"))

        pairs = [pair(n) for n in ("NeedsBad", "Late", "Independent", "Bad", "Absent", "CannotStart")]
        usable, notes = self.prepare(pairs, run)
        self.assertCountEqual(calls, ["Bad", "Late", "Independent", "CannotStart"])
        self.assertEqual(usable, [pair("Independent")])
        self.assertEqual(notes, [
            "New.fromNeedsBad: GoldbachCircleToolkit.Bad did not compile",
            "New.fromLate: compiling GoldbachCircleToolkit.Late exceeded the budget",
            "New.fromBad: GoldbachCircleToolkit.Bad did not compile",
            "New.fromAbsent: GoldbachCircleToolkit.Absent did not compile",
            "New.fromCannotStart: GoldbachCircleToolkit.CannotStart did not compile",
        ])
        with self.assertRaises(FileNotFoundError):
            gate._compute_module_ancestors(self.plan)

    def test_deadline_applies_to_each_launch_and_preserves_ready_pairs(self):
        self.add("A")
        self.add("B", "import GoldbachCircleToolkit.A")
        self.add("C", "import GoldbachCircleToolkit.B")
        timeouts = []

        def run(cmd, **kwargs):
            timeouts.append(kwargs["timeout"])
            return subprocess.CompletedProcess(cmd, 0)

        pairs = [pair("C"), pair("B"), pair("Existing")]
        with patch.object(gate.time, "perf_counter", side_effect=[100, 104, 110]):
            usable, notes = self.prepare(pairs, run, end=115)
        self.assertEqual(timeouts, [15, 11])
        self.assertEqual(usable, pairs[1:])
        self.assertEqual(notes, ["New.fromC: compile budget used up"])

    def test_cycles_missing_modules_and_uncompiled_targets_never_run(self):
        self.add("A", "import GoldbachCircleToolkit.B")
        self.add("B", "import GoldbachCircleToolkit.A")
        self.add("NotAudited")
        pairs = [pair("A"), pair("Unknown"), pair("Existing", "NotAudited"), pair("Existing")]
        usable, notes = self.prepare(pairs, AssertionError("unexpected compile"))
        self.assertEqual(usable, [pair("Existing")])
        self.assertEqual(len(notes), 3)

    def test_serial_and_parallel_emit_one_identical_confirmation_and_receipt(self):
        self.add("A")
        self.add("B")
        sources, receipts = [], []
        pairs = [pair("B"), pair("A")]
        for jobs in ("1", "2"):
            calls = []

            def run(cmd, **kwargs):
                if "-o" in cmd:
                    calls.append(Path(cmd[-1]).stem)
                    return subprocess.CompletedProcess(cmd, 0)
                text = Path(cmd[-1]).read_text(encoding="utf-8")
                sources.append(text)
                self.assertCountEqual(calls, ["B", "A"])
                marker = 'related-check 0'
                line = text.splitlines().index(f'#print "{marker}"') + 1
                msg = {"severity": "information", "pos": {"line": line}, "data": marker}
                return subprocess.CompletedProcess(cmd, 1, stdout=json.dumps(msg))

            with patch.object(gate.subprocess, "run", side_effect=run):
                receipt = gate._confirm_related_pairs(
                    pairs, self.plan, self.root, self.root, self.compiled, "lean",
                    self.root, {"GOLDBACH_RELATED_JOBS": jobs},
                )
            if jobs == "1":
                self.assertEqual(calls, ["B", "A"])
            receipt.pop("elapsed_seconds")
            receipts.append(receipt)
        self.assertEqual(len(sources), 2)
        self.assertEqual(sources[0], sources[1])
        self.assertEqual(receipts[0], receipts[1])
        self.assertEqual(receipts[0]["results"], [
            dict(pairs[0], result={"attempt": "exact", "detail": ""}),
            dict(pairs[1], result=None),
        ])
