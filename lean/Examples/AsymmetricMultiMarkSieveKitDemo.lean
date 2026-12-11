/-
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.AsymmetricMultiMarkSieveKit

open GoldbachCircleToolkit.AsymmetricMultiMarkSieve

namespace GoldbachCircleToolkitExamples

/-- Kernel-audited pure Bombieri--Vinogradov multi-mark certificate yields the pointwise asymmetric P2 lower bound. -/
theorem asymmetricMultiMarkPureBVDemo {Y M_excl : ℕ} {Cand : Finset ℕ}
    (hC : IsValidRoughCandSet tier1GoldbachPureBV Y M_excl Cand)
    {δ_m : ℝ} (hδm_lt : δ_m < 1 / (2 * (dCut : ℝ)))
    (hδm_le : δ_m ≤ 1 - (tier1GoldbachPureBV.aReal / (tier1GoldbachPureBV.aReal - 1)) *
      tier1GoldbachPureBV.cutR tier1GoldbachPureBV.iBeta) :
    directTableSiftedSum tier1GoldbachPureBV Y M_excl Cand
      - badSwitchedSum tier1GoldbachPureBV Y Cand δ_m
      - (65536 * (tier1GoldbachPureBV.table.length : ℝ)) *
          (((Cand.filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
           ((Cand.filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ)) ≤
      ((goodAsymmetricCand tier1GoldbachPureBV Cand).card : ℝ) :=
  pointwise_asymmetric_multimark_sieve_bound tier1_kernel_audited hC hδm_lt (by norm_num [tier1GoldbachPureBV, TierSpec.aReal]) hδm_le

end GoldbachCircleToolkitExamples
