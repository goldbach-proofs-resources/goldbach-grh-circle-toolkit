#!/usr/bin/env python3
"""Offline unit and CLI tests for `skills/lean-ci-memory-precommit/scripts/precheck.py`."""
from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PRECHECK_SCRIPT = REPO_ROOT / "skills" / "lean-ci-memory-precommit" / "scripts" / "precheck.py"


def _load_precheck():
    spec = importlib.util.spec_from_file_location("lean_ci_precheck_mod", PRECHECK_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


precheck = _load_precheck()


def _scrub_lean_from_env(base_env: dict[str, str]) -> dict[str, str]:
    env = dict(base_env)
    raw_path = env.get("PATH", "")
    kept = [
        seg
        for seg in raw_path.split(os.pathsep)
        if seg and ".elan" not in seg.lower() and "lean" not in Path(seg).name.lower()
    ]
    env["PATH"] = os.pathsep.join(kept)
    return env


class LeanCiMemoryPrecheckTest(unittest.TestCase):
    def test_5000_digit_decimal_literal_never_crashes_python311_limit(self) -> None:
        digits_5000 = "9" * 5000
        src = (
            "import Mathlib.Data.Nat.Basic\n"
            f"def giantConst : Nat := {digits_5000}\n"
            f"theorem giant_pow : 2 ^ {digits_5000} > 0 := by positivity\n"
            f"def giant_shift : Nat := 1 <<< {digits_5000}\n"
            f"set_option maxHeartbeats {digits_5000} in\n"
            f"set_option maxRecDepth {digits_5000} in\n"
            "theorem after_giant : True := trivial\n"
        )
        res = precheck.scan_source(src)
        tags = {(sev, tag) for sev, tag, _ in res}
        self.assertIn(("WARN", "dec-single"), tags)
        self.assertIn(("WARN", "pow-literal"), tags)
        self.assertIn(("ERROR", "shl-literal"), tags)
        self.assertIn(("WARN", "heartbeats-high"), tags)
        self.assertIn(("WARN", "recdepth"), tags)

    def test_no_false_positive_on_small_shift_or_simp_decide_config_or_arithmetic(self) -> None:
        src = (
            "import Mathlib.Data.Nat.Basic\n"
            "def chunkShift : Nat := 1 <<< 16\n"
            "theorem shift_rfl : (1 <<< 16) = 65536 := rfl\n"
            "theorem simp_cfg (n : Nat) : n * 2 / 2 = n ^ 1 := by\n"
            "  simp (config := { decide := true }) only [Nat.mul_div_cancel, Nat.pow_one]\n"
            "theorem small_decide : Nat.Prime 97 := by decide\n"
        )
        res = precheck.scan_source(src)
        non_pass = [(sev, tag, msg) for sev, tag, msg in res if sev != "PASS"]
        self.assertEqual(non_pass, [])

    def test_preserves_pr310_file_level_heartbeats_error_and_scoped_high_warn(self) -> None:
        bare_src = "set_option maxHeartbeats 400000\ntheorem t : True := trivial\n"
        bare_res = precheck.scan_source(bare_src)
        self.assertIn(("ERROR", "heartbeats"), {(s, t) for s, t, _ in bare_res})

        scoped_ok = "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial\n"
        self.assertEqual([x for x in precheck.scan_source(scoped_ok) if x[0] != "PASS"], [])

        scoped_high = (
            "set_option maxHeartbeats 1_200_000 in\ntheorem t1 : True := trivial\n"
            "set_option maxHeartbeats 0 in\ntheorem t2 : True := trivial\n"
        )
        high_res = [x for x in precheck.scan_source(scoped_high) if x[0] != "PASS"]
        self.assertEqual(len(high_res), 2)
        self.assertTrue(all(sev == "WARN" and tag == "heartbeats-high" for sev, tag, _ in high_res))

    def test_preserves_pr310_decide_kernel_plift_barrier_and_heavy_plift_rules(self) -> None:
        eight_dk = "\n".join(
            [f"theorem dk_{i} : {i} < {i + 1} := by decide +kernel" for i in range(8)]
        )
        res_no_barrier = precheck.scan_source(eight_dk + "\n")
        self.assertIn(("ERROR", "no-barrier"), {(s, t) for s, t, _ in res_no_barrier})

        with_barrier = (
            eight_dk
            + "\ndef syncBarrier : PLift (0 < 1 ∧ 1 < 2) := ⟨⟨dk_0, dk_1⟩⟩\n"
        )
        res_ok = precheck.scan_source(with_barrier)
        self.assertNotIn(("ERROR", "no-barrier"), {(s, t) for s, t, _ in res_ok})
        self.assertIn(("PASS", "barrier"), {(s, t) for s, t, _ in res_ok})

        heavy_plift = "def badPlift : PLift (0 < 1) := ⟨by decide +kernel⟩\n"
        res_heavy = precheck.scan_source(heavy_plift)
        self.assertIn(("WARN", "heavy-plift"), {(s, t) for s, t, _ in res_heavy})

    def test_preserves_pr310_shl_pow_exp_threshold_elab_async_reduce_rfl_and_hex(self) -> None:
        big_hex = "0x" + ("f" * 70_000)
        src = (
            "set_option exponentiation.threshold 1024\n"
            "set_option Elab.async false\n"
            "def badMask : Nat := 1 <<< 1_048_576\n"
            "theorem warnShift : (1 <<< 2048) > 0 := by positivity\n"
            "theorem warnPow : 2 ^ 512 > 0 := by positivity\n"
            "theorem warnTower : 2 ^ 2 ^ 16 > 0 := by positivity\n"
            "theorem safeKernelPow : 2 ^ 512 > 0 := by decide +kernel\n"
            f"def tableHex : Nat := {big_hex}\n"
            "theorem badReduce : 1 = 1 := by reduce; rfl\n"
            "theorem safeConv : 1 = 1 := by conv => rhs; reduce; try exact rfl\n"
        )
        res = precheck.scan_source(src)
        by_tag = {(sev, tag) for sev, tag, _ in res}
        self.assertIn(("ERROR", "exp-threshold"), by_tag)
        self.assertIn(("ERROR", "elab-async"), by_tag)
        self.assertIn(("ERROR", "shl-literal"), by_tag)
        self.assertIn(("WARN", "shl-literal"), by_tag)
        self.assertIn(("WARN", "pow-literal"), by_tag)
        self.assertIn(("WARN", "hex-single"), by_tag)
        self.assertIn(("ERROR", "reduce-rfl"), by_tag)

    def test_strips_nested_comments_plain_strings_raw_strings_and_char_literals(self) -> None:
        src = (
            "import Mathlib.Data.Nat.Basic\n"
            "/- outer /- nested:\n"
            "   set_option exponentiation.threshold 9999\n"
            "   set_option Elab.async false\n"
            "   set_option maxHeartbeats 500000\n"
            "   def x := 1 <<< 2000000 -/ still comment -/\n"
            "-- line comment: by reduce; rfl\n"
            'def s1 : String := "set_option maxHeartbeats 900000 and 2 ^ 1024"\n'
            'def s2 : String := r#"import New.grh\nset_option Elab.async false"#\n'
            "def ch : Char := '\\''\n"
            "theorem ok : True := trivial\n"
        )
        res = [x for x in precheck.scan_source(src, fast_track=True) if x[0] != "PASS"]
        self.assertEqual(res, [])

    def test_folded_monolithic_proof_broad_mathlib_simp_and_grh_import_rules(self) -> None:
        long_body = "\n".join(["  have h : True := trivial"] * 260)
        mono_src = f"theorem huge_thm : True := by\n{long_body}\n  exact trivial\n"
        mono_res = [x for x in precheck.scan_source(mono_src, max_thm_lines=250) if x[0] != "PASS"]
        self.assertEqual(len(mono_res), 1)
        sev, tag, msg = mono_res[0]
        self.assertEqual((sev, tag), ("WARN", "monolithic-proof"))
        self.assertIn("Elab.async", msg)
        self.assertIn("private lemma", msg)
        self.assertNotIn("1.56", msg)

        # Broad Mathlib + 10 unbounded simp/aesop vs @[simp] + simp only
        unbounded = "\n".join(
            [f"lemma u{i} (n : Nat) : n + 0 = n := by simp" for i in range(9)]
            + ["lemma u9 (n : Nat) : n = n := by aesop"]
        )
        res_simp = [x for x in precheck.scan_source(f"import Mathlib\n{unbounded}\n") if x[0] != "PASS"]
        self.assertEqual([(s, t) for s, t, _ in res_simp], [("WARN", "broad-mathlib-simp")])

        bounded = "\n".join(
            [f"@[simp] lemma b{i} (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]" for i in range(15)]
        )
        self.assertEqual(
            [x for x in precheck.scan_source(f"import Mathlib\n{bounded}\n") if x[0] != "PASS"],
            [],
        )

        # GRH import: WARN by default, ERROR under --fast-track, zero unsourced timing claims
        grh_src = "import New.grh\ntheorem g : True := trivial\n"
        grh_warn = [x for x in precheck.scan_source(grh_src, fast_track=False) if x[0] != "PASS"]
        self.assertEqual([(s, t) for s, t, _ in grh_warn], [("WARN", "grh-import")])
        self.assertNotIn("75", grh_warn[0][2])

        grh_err = [x for x in precheck.scan_source(grh_src, fast_track=True) if x[0] != "PASS"]
        self.assertEqual([(s, t) for s, t, _ in grh_err], [("ERROR", "grh-import")])

    def test_cli_multi_file_and_json_under_pythonutf8_zero_without_lean_on_path(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            f1 = work / "CleanUnicode.lean"
            f2 = work / "GrhDraft.lean"
            f1.write_text(
                "-- Unicode comment: ∀ n : ℕ, n ≥ 0 → ℝ\ntheorem «ok» : True := trivial\n",
                encoding="utf-8",
                newline="\n",
            )
            f2.write_text(
                "import TwistedPrimeSumGRH.MajorArcGRH\ntheorem t : True := trivial\n",
                encoding="utf-8",
                newline="\n",
            )

            env = _scrub_lean_from_env(os.environ)
            env["PYTHONUTF8"] = "0"

            # Default mode: `grh-import` is WARN -> exit code 0
            r_warn = subprocess.run(
                [sys.executable, str(PRECHECK_SCRIPT), str(work), "--json"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_warn.returncode, 0, r_warn.stderr)
            payload = json.loads(r_warn.stdout)
            self.assertEqual(payload["files_scanned"], 2)
            self.assertEqual(payload["errors"], 0)
            self.assertEqual(payload["warnings"], 1)

            # `--fast-track`: `grh-import` escalates to ERROR -> exit code 1
            r_ft = subprocess.run(
                [sys.executable, str(PRECHECK_SCRIPT), str(f2), "--fast-track"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_ft.returncode, 1)
            self.assertIn("[ERROR] grh-import:", r_ft.stdout)


if __name__ == "__main__":
    unittest.main()
