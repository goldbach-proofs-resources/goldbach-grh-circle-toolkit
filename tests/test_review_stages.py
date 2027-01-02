"""Regression cases for review routing and group-only receipts."""
import contextlib
from datetime import datetime, timezone
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import ci_pr_gate as gate


NOW = datetime(2026, 12, 16, 9, tzinfo=timezone.utc)


def snapshot(**changes):
    pr = dict(number=1, title="Proof", isDraft=False, headRefOid="1" * 40, baseRefOid="2" * 40,
              baseRefName="main", mergeable="MERGEABLE", mergeStateStatus="BEHIND",
              reviewDecision="REVIEW_REQUIRED", statusCheckRollup=[
                  dict(name="main-guard", workflowName="Main Branch Guard", status="COMPLETED",
                       conclusion="SUCCESS", completedAt="2026-12-16T08:00:00Z"),
                  dict(name="pr-auto-gate", workflowName="Deterministic PR Auto-Gate",
                       status="COMPLETED", conclusion="SUCCESS", completedAt="2026-12-16T08:05:00Z")])
    return {**pr, **changes}


class ReviewStages(unittest.TestCase):
    def test_check_age_is_not_approval_or_merge_eligibility(self):
        result = gate.review_stage(snapshot(), NOW)
        self.assertEqual(result["next_action"], "REVIEW_NOW")
        self.assertTrue(result["behind"])
        self.assertEqual(result["seconds_since_checks"], 55 * 60)
        self.assertNotIn("weak_model_can_approve_and_merge", result)

    def test_hold_precedes_green(self):
        for fields, expected in [
            (dict(isDraft=True), "DRAFT"), (dict(reviewDecision="CHANGES_REQUESTED"), "AUTHOR_CHANGES"),
            (dict(mergeable="CONFLICTING"), "RESOLVE_CONFLICT"),
            (dict(mergeable="UNKNOWN"), "REFRESH"), (dict(headRefOid=None), "REFRESH"),
            (dict(mergeStateStatus="UNKNOWN"), "REFRESH"), (dict(baseRefName="other"), "REFRESH"),
            (dict(reviewDecision=None), "REFRESH"), (dict(reviewDecision="APPROVED"), "SYNC_AND_RECHECK"),
            (dict(reviewDecision="APPROVED", mergeStateStatus="BLOCKED"), "CHECK_PROTECTION"),
            (dict(reviewDecision="APPROVED", mergeStateStatus="CLEAN"), "VERIFY_FOR_QUEUE"),
        ]:
            with self.subTest(fields=fields):
                self.assertEqual(gate.review_stage(snapshot(**fields), NOW)["next_action"], expected)

    def test_require_both_named_checks_with_expected_workflows(self):
        a, b = snapshot()["statusCheckRollup"]
        for checks in ([], [a], [b, b], [a, b, b], [a, dict(b, workflowName="Other")],
                       [a, dict(b, name="lean-kernel-gate")], [a, dict(b, status="IN_PROGRESS")],
                       [a, dict(b, conclusion="SKIPPED")], [a, dict(b, conclusion="NEUTRAL")]):
            r = gate.review_stage(snapshot(statusCheckRollup=checks), NOW)
            self.assertEqual(r["next_action"], "WAIT_CHECKS")
            self.assertFalse(r["required_checks_green"])
            self.assertIsNone(r["seconds_since_checks"])
        self.assertEqual(gate.review_stage(snapshot(statusCheckRollup=[a, dict(b, conclusion="FAILURE")]),
                                           NOW)["next_action"], "FIX_CHECKS")

    def test_priority_and_unknown_timing(self):
        new = snapshot(number=2)
        new["statusCheckRollup"][0]["completedAt"] = "not-a-timestamp"
        q = gate.review_overview([new, snapshot(number=3, isDraft=True), snapshot()], NOW)
        self.assertEqual([r["number"] for r in q["prs"]], [1, 2, 3])
        self.assertIsNone(q["prs"][1]["seconds_since_checks"])
        self.assertEqual(q["counts"], {"REVIEW_NOW": 2, "DRAFT": 1})

    def test_overview_only_reads_metadata(self):
        out = io.StringIO()
        with patch.object(gate, "_gh_json_with_retry", return_value=[snapshot()]) as gh, \
                patch.object(gate.subprocess, "run", side_effect=AssertionError), \
                contextlib.redirect_stdout(out):
            self.assertEqual(gate.main(["queue", "--overview", "--json"]), 0)
        gh.assert_called_once()
        self.assertEqual(gh.call_args.args[0][:3], ["gh", "pr", "list"])
        self.assertEqual(json.loads(out.getvalue())["counts"], {"REVIEW_NOW": 1})

    def test_queue_retries_truncated_responses_without_returning_partial_data(self):
        from subprocess import CompletedProcess
        truncated = CompletedProcess([], 1, "", "unexpected end of JSON input")
        partial = CompletedProcess([], 0, '[{"number": 1},', "")
        valid = CompletedProcess([], 0, '[{"number": 2}]', "")
        with patch.object(gate.time, "sleep") as sleep, patch.object(
            gate.subprocess, "run", side_effect=[truncated, partial, valid]
        ):
            self.assertEqual(gate._list_queue_prs(None, 50), [{"number": 2}])
            self.assertEqual(sleep.call_count, 2)
        with patch.object(gate.time, "sleep"), patch.object(
            gate.subprocess, "run", return_value=truncated
        ) as run:
            with self.assertRaisesRegex(RuntimeError, "unexpected end of JSON"):
                gate._list_queue_prs(None, 50)
            self.assertEqual(run.call_count, 3)
        with patch.object(gate.subprocess, "run", return_value=CompletedProcess([], 1, "", "HTTP 403")) as run:
            with self.assertRaisesRegex(RuntimeError, "403"):
                gate._list_queue_prs(None, 50)
            run.assert_called_once()

    def test_full_queue_rejects_head_drift_and_keeps_fetch_errors(self):
        from subprocess import CompletedProcess
        with tempfile.TemporaryDirectory() as td, \
                patch.object(gate, "_list_queue_prs", return_value=[snapshot()]), \
                patch.object(gate, "_Synthesize_pr_checkout_commit", side_effect=AssertionError), \
                patch.object(gate.subprocess, "check_output", return_value="2" * 40):
            for code, reason in [(0, "STALE_SNAPSHOT"), (1, "FETCH_FAILED")]:
                with patch.object(gate.subprocess, "run", return_value=CompletedProcess([], code)):
                    q = gate.scan_open_pr_queue(Path(td))
                self.assertEqual(q["prs"][0]["bucket"], reason)
                self.assertFalse(q["prs"][0]["weak_model_can_approve_and_merge"])
                self.assertFalse(q["conflict_free_merge_batch"])


class GroupReceipt(unittest.TestCase):
    args = ["evaluate", "--merge-group", "--base-root", "base", "--pr-root", "candidate",
            "--base-sha", "a" * 40, "--pr-sha", "b" * 40]

    def test_rejects_pr_labels_short_sha_and_test_shortcuts(self):
        with contextlib.redirect_stderr(io.StringIO()), \
                patch.object(gate, "evaluate_pr_trees", side_effect=AssertionError):
            for extra in (["--pr", "1"], ["--pr-number", "1"], ["--skip-tests"],
                          ["--base-sha", "main"], ["--pr-sha", "a" * 40]):
                self.assertEqual(gate.main(self.args + extra), 2)

    def test_success_is_never_an_individual_approval(self):
        for status, lean in (("PASS", "PASS"), ("WARN", "PASS"), ("NOT_APPLICABLE", "PASS"),
                             ("PASS", "NOT_APPLICABLE"), ("PASS", "SKIPPED")):
            report = dict(final_decision=gate.VERDICT_ESCALATE if lean == "SKIPPED" else gate.VERDICT_READY,
                          weak_model_can_approve_and_merge=True, problems=[], failed_gates=[],
                          gates={"G6_MERGE_CLEAN": dict(status=status, problems=[]),
                                 "G5_LEAN_KERNEL_REPLAY": dict(status=lean)})
            with tempfile.TemporaryDirectory() as td, contextlib.redirect_stdout(io.StringIO()), \
                    patch.object(gate, "_matches_group", return_value=True), \
                    patch.object(gate, "evaluate_pr_trees", return_value=report) as evaluate, \
                    patch.object(gate, "render_verdict_markdown", return_value=""):
                out = Path(td) / "result.json"
                rc = gate.main(self.args + ["--json-out", str(out)])
                receipt = json.loads(out.read_text(encoding="utf-8"))
                self.assertEqual(evaluate.call_args.kwargs["repo_git_dir"], Path("candidate"))
                self.assertEqual(rc, int(status != "PASS" or lean == "SKIPPED"))
                self.assertFalse(receipt["weak_model_can_approve_and_merge"])
                self.assertEqual(receipt["merge_group_head_sha"], "b" * 40)
                expected = "MERGE_GROUP_CHECKS_PASSED" if status == "PASS" else gate.VERDICT_BLOCKED
                self.assertEqual(receipt["final_decision"], gate.VERDICT_PENDING_LEAN
                                 if lean == "SKIPPED" else expected)
