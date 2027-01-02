#!/usr/bin/env python3
"""Offline unit tests for `scripts/parity_wall_forge.py` (100% Python stdlib)."""
from __future__ import annotations

import contextlib
import io
import json
import math
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import parity_wall_forge as pwf  # noqa: E402


class ParityWallForgeKernelTest(unittest.TestCase):
    def test_fft_roundtrip_and_rfft_match_direct_dft(self) -> None:
        vec = [1.5, -0.25, 3.0, 0.75, -2.0, 4.125, 0.0, -1.25]
        c_in = [complex(v, 0.0) for v in vec]
        freq = pwf.fft_radix2(c_in, inverse=False)
        back = pwf.fft_radix2(freq, inverse=True)
        for orig, rec in zip(c_in, back):
            self.assertAlmostEqual(orig.real, rec.real, places=11)
            self.assertAlmostEqual(orig.imag, rec.imag, places=11)

        r_freq = pwf.rfft_full_radix2(vec, len(vec))
        for a, b in zip(freq, r_freq):
            self.assertAlmostEqual(a.real, b.real, places=11)
            self.assertAlmostEqual(a.imag, b.imag, places=11)

    def test_ap3_shifted_parseval_matches_brute_force(self) -> None:
        seq = [0.5, -1.2, 0.0, 2.3, -0.7, 1.1, -0.4, 0.9, -1.5, 0.2, 0.8]
        brute = 0.0
        n = len(seq)
        for a in range(n):
            for c in range(n):
                if a == c:
                    continue
                if ((a + c) & 1) == 0:
                    b = (a + c) >> 1
                    brute += seq[a] * seq[b] * seq[c]
        fft_size = 1 << (2 * n + 1).bit_length()
        fast = pwf.ap3_shifted_parseval(seq, fft_size)
        self.assertAlmostEqual(fast, brute, places=10)

    def test_cholesky_toeplitz_exact_small_orders_and_collapse(self) -> None:
        # 2x2 Toeplitz [[1, r], [r, 1]] has det = 1 - r^2, pred_var(M=2) = 1 - r^2.
        # 3x3 Toeplitz [[1, r, 0], [r, 1, r], [0, r, 1]] has det = 1 - 2*r^2,
        # so pred_var(M=3) = (1 - 2*r^2) / (1 - r^2).
        r = 0.4
        prof = pwf.cholesky_toeplitz_profile([1.0, r, 0.0], [1, 2, 3])
        self.assertAlmostEqual(prof[0]["pred_var"], 1.0, places=12)
        self.assertAlmostEqual(prof[1]["pred_var"], 1.0 - r * r, places=12)
        self.assertAlmostEqual(prof[2]["pred_var"], (1.0 - 2.0 * r * r) / (1.0 - r * r), places=12)

        # Singular Toeplitz [[1, 1], [1, 1]] collapses at M=2
        sing = pwf.cholesky_toeplitz_profile([1.0, 1.0, 1.0], [1, 2, 3])
        self.assertFalse(sing[0]["rank_collapsed"])
        self.assertTrue(sing[1]["rank_collapsed"])
        self.assertEqual(sing[1]["pred_var"], 0.0)
        self.assertIsNone(sing[1]["szego_entropy"])

    def test_ramanujan_tau_known_values(self) -> None:
        tau = pwf.compute_ramanujan_tau_table(13)
        expected = {
            1: 1,
            2: -24,
            3: 252,
            4: -1472,
            5: 4830,
            6: -6048,
            7: -16744,
            11: 534612,
            13: -577738,
        }
        for k, val in expected.items():
            self.assertEqual(tau[k], val)


class ParityWallForgeModulesTest(unittest.TestCase):
    def test_bispectrum_gue_and_half_integer_conservation(self) -> None:
        res = pwf.run_bispectrum(n_points=64, seed=2026)
        self.assertLess(res["max_subcritical_abs_b3_gue"], 1e-12)
        self.assertLess(res["max_half_integer_conservation_residual"], 1e-12)
        for row in res["thin_strip_gap"]:
            a = row["alpha"]
            self.assertAlmostEqual(row["gue_integral_exact"], 0.5 * a * a, places=12)
            self.assertLess(row["quad_error"], 1e-12)
            self.assertEqual(row["half_int_ah_integral"], 0.0)
            self.assertAlmostEqual(row["m2_flip_integral"], -0.5 * a * a, places=12)

    def test_prime_triple_double_coprime_calibration_and_m2_flip(self) -> None:
        res = pwf.run_prime_triple()
        self.assertGreater(res["p1_count"], 300)
        self.assertEqual(res["p3_count"], 13)
        self.assertLess(res["max_abs_rel_error"], 0.10)
        for row in res["shifts"]:
            self.assertGreater(row["obs_over_pred"], 0.90)
            self.assertLess(row["obs_over_pred"], 1.10)
            self.assertEqual(row["m2_sign_flip_ratio"], -1.0)
            self.assertEqual(row["rank2_m2_ratio"], 1.0)

    def test_sl3_cubic_determinant_exact_separation(self) -> None:
        res = pwf.run_sl3_cubic(p_max=97)
        self.assertEqual(res["prime_count"], 25)
        self.assertLess(res["max_abs_err_true_vs_plus1"], 1e-12)
        self.assertLess(res["max_abs_err_flip_vs_minus1"], 1e-12)

    def test_szego_riesz_subcritical_blindness_and_supercritical_split(self) -> None:
        res = pwf.run_szego(m_crit=16, a_riesz=0.95, depth=6)
        self.assertEqual(res["max_subcritical_fourier_leak"], 0.0)
        by_m = {row["M"]: row for row in res["profiles"]}

        # Subcritical horizon M <= M_crit + 1 (max_lag <= M_crit): all 3 measures identical = 1.0
        for m_sub in (9, 17):
            self.assertEqual(by_m[m_sub]["regime"], "SUBCRITICAL")
            self.assertAlmostEqual(by_m[m_sub]["smooth_ac_pred_var"], 1.0, places=12)
            self.assertAlmostEqual(by_m[m_sub]["riesz_singular_pred_var"], 1.0, places=12)
            self.assertAlmostEqual(by_m[m_sub]["atomic_ah_pred_var"], 1.0, places=12)
            self.assertFalse(by_m[m_sub]["atomic_rank_collapsed"])

        # First supercritical order M = M_crit + 2 = 18: AH collapses to 0, Riesz = 1 - (a/2)^2
        self.assertEqual(by_m[18]["regime"], "SUPERCRITICAL")
        self.assertAlmostEqual(by_m[18]["smooth_ac_pred_var"], 1.0, places=12)
        self.assertAlmostEqual(
            by_m[18]["riesz_singular_pred_var"], 1.0 - 0.25 * (0.95 ** 2), places=12
        )
        self.assertEqual(by_m[18]["atomic_ah_pred_var"], 0.0)
        self.assertTrue(by_m[18]["atomic_rank_collapsed"])

        # Riesz decays strictly below its first supercritical plateau by M=160 while staying > 0
        self.assertLess(by_m[160]["riesz_singular_pred_var"], 0.50)
        self.assertGreater(by_m[160]["riesz_singular_pred_var"], 0.20)

    def test_tao_dilation_m2_invariance_and_markov_detection(self) -> None:
        res = pwf.run_tao_dilation(limit=15000, seed=2026)
        seqs = {s["sequence"]: s for s in res["sequences"]}
        self.assertEqual(seqs["true_liouville"]["mean_dilation_violation"], 0.0)
        self.assertEqual(seqs["m2_flip_neg_liouville"]["mean_dilation_violation"], 0.0)
        self.assertGreater(seqs["correlated_markov_fake"]["mean_dilation_violation"], 0.35)
        self.assertEqual(res["m2_corr_diff"], 0.0)
        self.assertEqual(res["m2_entropy_diff"], 0.0)
        self.assertTrue(res["cross_scale_renormalization"][0]["enters_subcritical"])

    def test_rough_control_strict_omega_and_fft_sparse_agreement(self) -> None:
        res = pwf.run_rough_control(x_start=4000, n_bins=16, n_perms=20, seed=123)
        self.assertTrue(res["strict_omega_in_1_2"])
        self.assertLess(res["fft_vs_sparse_abs_err"], 1e-8)
        self.assertAlmostEqual(res["rank2_l2_m2_ratio"], 1.0, places=12)
        self.assertAlmostEqual(res["rank3_ap3_m2_ratio"], -1.0, places=12)
        self.assertGreater(res["stratified_null_std"], 0.0)
        self.assertEqual(len(res["buyi_3body_tensor"]), 4)

    def test_cli_all_json_and_single_subcommand(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = pwf.main(["all", "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["tool"], "parity_wall_forge")
        self.assertEqual(
            set(data["modules"].keys()),
            {"bispectrum", "prime_triple", "sl3_cubic", "szego", "tao_dilation", "rough_control"},
        )

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            rc2 = pwf.main(["sl3-cubic"])
        self.assertEqual(rc2, 0)
        self.assertIn("SL_3 Cubic Determinant", buf2.getvalue())


if __name__ == "__main__":
    unittest.main()
