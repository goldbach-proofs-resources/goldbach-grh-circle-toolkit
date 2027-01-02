"""Offline checks for the PR gate's pinned Lean dependency setup."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (ROOT / ".github/workflows/pr-auto-gate.yml").read_text(encoding="utf-8")
STEPS = WORKFLOW.split("\n      - name: ")
LOCKS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
BASH = shutil.which("bash")


class LeanDependencySetup(unittest.TestCase):
    def setUp(self):
        self.stage, self.hydrate = [
            step for step in STEPS if "SRC_ENV=" in step or "lake exe cache get" in step
        ]

    def test_no_workflow_cache_and_lean_only_setup(self):
        self.assertNotRegex(WORKFLOW, r"""(?im)^\s*(?:-\s*)?uses:\s*['"]?actions/cache(?:/|@)""")
        self.assertIn('SRC_ENV="trusted-base/.github/ci-lean-env"', self.stage)
        for step in (self.stage, self.hydrate):
            self.assertIn("if: steps.detect_lean.outputs.touches_lean == 'true'", step)
            self.assertNotIn("continue-on-error", step)
        self.assertRegex(self.hydrate, r"/leanprover/elan/[0-9a-f]{40}/elan-init\.sh")
        gate = next(step for step in STEPS if "id: run_gate" in step)
        self.assertLess(STEPS.index(self.hydrate), STEPS.index(gate))
        self.assertIn('--lean-project "$RUNNER_TEMP/lean-mathlib-env"', gate)

    @unittest.skipUnless(os.name == "posix" and BASH, "Actions uses Bash")
    def test_only_trusted_locks_reach_lake_and_fetch_failure_stops_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = dict(HOME=tmp, RUNNER_TEMP=tmp, PATH=os.defpath)
            for tree in ("trusted-base", "pr-tree"):
                locks = root / tree / ".github/ci-lean-env"
                locks.mkdir(parents=True)
                for name in LOCKS:
                    (locks / name).write_text(tree, encoding="utf-8")

            def run(step):
                script = textwrap.dedent(step.split("        run: |\n", 1)[1])
                return subprocess.run([BASH, "-e", "-c", script], cwd=root, env=env,
                                      text=True, capture_output=True)

            staged = run(self.stage)
            self.assertEqual(staged.returncode, 0, staged.stderr)
            lake = root / ".elan/bin/lake"
            lake.parent.mkdir(parents=True)
            lake.write_text('#!/bin/sh\necho "$PWD"\necho "$@"\nexit 19\n', encoding="utf-8")
            lake.chmod(0o755)
            env["PATH"] = tmp  # Neither curl nor a system Lake may be used.
            fetched = run(self.hydrate)
            self.assertEqual(fetched.returncode, 19, fetched.stderr)
            directory, args = fetched.stdout.splitlines()
            self.assertEqual(args, "exe cache get")
            self.assertEqual(Path(directory), (root / "lean-mathlib-env").resolve())
            for name in LOCKS:
                self.assertEqual((Path(directory) / name).read_text(encoding="utf-8"), "trusted-base")
