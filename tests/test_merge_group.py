"""Run the auto-gate workflow's Bash steps against local candidate commits."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import ci_pr_gate
WORKFLOWS = ROOT / ".github" / "workflows"
GATE = (WORKFLOWS / "pr-auto-gate.yml").read_text(encoding="utf-8")


def workflow_step(step_id: str) -> str:
    block = GATE.split(f"        id: {step_id}\n", 1)[1].split("\n      - name:", 1)[0]
    return textwrap.dedent(block.split("        run: |\n", 1)[1])


class MergeGroupWiring(unittest.TestCase):
    def test_required_checks_and_event_inputs(self):
        for name in ("main-guard", "pr-auto-gate"):
            workflow = (WORKFLOWS / f"{name}.yml").read_text(encoding="utf-8")
            self.assertIn("  pull_request:\n", workflow)
            self.assertIn("  merge_group:\n    types: [checks_requested]\n    branches: [main]", workflow)
            self.assertIn(f"    name: {name}\n", workflow)
        self.assertIn("GROUP_BASE: ${{ github.event.merge_group.base_sha }}", GATE)
        self.assertIn("GROUP_HEAD: ${{ github.event.merge_group.head_sha }}", GATE)
        self.assertIn("ref: ${{ steps.resolve_refs.outputs.base_ref }}", GATE)
        self.assertIn("HEAD_SHA: ${{ steps.resolve_refs.outputs.head_ref }}", GATE)
        self.assertIn("EXTRA_ARGS+=(--merge-group)", workflow_step("run_gate"))


@unittest.skipUnless(os.name == "posix" and shutil.which("bash") and shutil.which("git"),
                     "the Actions runner uses POSIX Bash and Git")
class MergeGroupCheckout(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        repo = cls.root / "pr-tree"
        repo.mkdir()
        cls.env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                       GIT_AUTHOR_NAME="Test", GIT_AUTHOR_EMAIL="test@example.org",
                       GIT_COMMITTER_NAME="Test", GIT_COMMITTER_EMAIL="test@example.org")

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=repo, text=True, env=cls.env).strip()

        def commit(path, text):
            (repo / path).parent.mkdir(parents=True, exist_ok=True)
            (repo / path).write_text(text, encoding="utf-8")
            git("add", path)
            git("commit", "-qm", path)
            return git("rev-parse", "HEAD")

        git("init", "-q")
        (repo / ".gitignore").write_text("__pycache__/\n", encoding="utf8")
        git("add", ".gitignore")
        gate = "scripts/ci_pr_gate.py"
        cls.base = commit(gate, (ROOT / gate).read_text(encoding="utf-8"))
        git("worktree", "add", "--quiet", "--detach", "../trusted-base", cls.base)
        cls.docs = commit("docs/notes.md", "Docs only\n")
        git("checkout", "--quiet", "--detach", cls.base)
        cls.lean = commit("lean/GoldbachCircleToolkit/Test.lean", "import Mathlib\n")
        git("merge", "-q", "--no-ff", "-m", "queue docs after Lean", cls.docs)
        cls.group = git("rev-parse", "HEAD")
        cls.other = git("commit-tree", "HEAD^{tree}", "-p", cls.base, "-m", "unrelated branch")

    def run_step(self, step_id, *, success=True, **overrides):
        output = self.root / "output"
        output.write_text("", encoding="utf-8")
        env = dict(self.env, GITHUB_OUTPUT=str(output), GITHUB_EVENT_NAME="merge_group",
                   GITHUB_SHA=self.group, GROUP_BASE=self.base, GROUP_HEAD=self.group,
                   PR_BASE="main", BASE_SHA=self.base)
        env.update(overrides)
        result = subprocess.run(["bash", "-e", "-c", workflow_step(step_id)], cwd=self.root,
                                env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, success, result.stderr or result.stdout)
        if not success:
            self.assertEqual(output.read_text(encoding="utf-8"), "")
        return dict(line.split("=", 1) for line in output.read_text(encoding="utf-8").splitlines())

    def test_group_includes_lean_from_before_the_last_merge(self):
        refs = self.run_step("resolve_refs")
        self.assertEqual(refs, {"base_ref": self.base, "head_ref": self.group})
        detected = self.run_step("detect_lean", BASE_SHA=refs["base_ref"])
        self.assertEqual(detected, {"touches_lean": "true", "lane": "SAFE_MATH_SHARD"})

    def test_local_group_requires_matching_clean_checkouts(self):
        base, candidate = self.root / "trusted-base", self.root / "pr-tree"
        self.assertTrue(ci_pr_gate._matches_group(base, candidate, self.base, self.group))
        self.assertFalse(ci_pr_gate._matches_group(base, candidate, self.base, self.lean))
        self.assertFalse(ci_pr_gate._matches_group(candidate, base, self.group, self.base))
        edited = candidate / "docs/notes.md"
        original = edited.read_bytes()
        self.addCleanup(edited.write_bytes, original)
        edited.write_text("changed after checkout", encoding="utf-8")
        self.assertFalse(ci_pr_gate._matches_group(base, candidate, self.base, self.group))

    def test_normal_pr_still_uses_the_two_merge_parents(self):
        refs = self.run_step("resolve_refs", GITHUB_EVENT_NAME="pull_request")
        self.assertEqual(refs, {"base_ref": self.lean, "head_ref": self.docs})

    def test_single_parent_group_does_not_use_the_dispatch_fallback(self):
        checkout = ["git", "-C", str(self.root / "pr-tree"), "checkout", "-q", "--detach"]
        self.addCleanup(subprocess.check_call, checkout + [self.group], env=self.env)
        subprocess.check_call(checkout + [self.lean], env=self.env)
        refs = self.run_step("resolve_refs", GROUP_HEAD=self.lean, GITHUB_SHA=self.lean)
        self.assertEqual(refs, {"base_ref": self.base, "head_ref": self.lean})
        manual = self.run_step("resolve_refs", GITHUB_EVENT_NAME="workflow_dispatch")
        self.assertEqual(manual, {"base_ref": "main", "head_ref": self.lean})

    def test_invalid_group_never_falls_back_to_parents_or_main(self):
        for invalid in ({"GROUP_BASE": ""}, {"GROUP_HEAD": ""}, {"GROUP_BASE": "main"},
                        {"GROUP_BASE": self.group}, {"GROUP_BASE": self.other},
                        {"GITHUB_SHA": self.docs}, {"GROUP_HEAD": self.lean, "GITHUB_SHA": self.lean}):
            with self.subTest(invalid=invalid):
                self.run_step("resolve_refs", success=False, **invalid)
        self.run_step("detect_lean", success=False, BASE_SHA=self.lean)
