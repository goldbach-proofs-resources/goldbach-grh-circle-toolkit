# DivisorResidueBudgetKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/DivisorResidueBudgetKit.lean)
provides finite residue-class divisor budgets and linear sine-kernel majorants:

- **CRT residue-and-divisibility count**: `card_residue_and_dvd_le` proves
  `|{k ∈ [1, K] : k ≡ a [MOD s] ∧ d ∣ k}| ≤ K / (s * d) + 1` for coprime `s, d > 0`.
- **Finite divisor averages**: `divisor_quotient_reindex`, `sigma_one_average_reindex`,
  `sigma_one_average_le_two_mul` (`∑_{q=1}^Q σ₁(q) / q ≤ 2 * Q`), and
  `divisor_count_average_le_square` (`∑_{q=1}^Q τ(q) / q ≤ H_Q ^ 2`).
- **Residue-class double-sum budgets**: `abs_divisor_moebius_sum_le`,
  `residue_sum_of_divisor_majorant`, `summed_residue_budget`, and
  `summed_residue_budget_prime_modulus`.
- **Linear sine-kernel composition**: `sine_kernel_weighted_abs_le` and
  `sine_kernel_residue_sum_of_budget`.

The [examples](../../lean/Examples/DivisorResidueBudgetKitDemo.lean)
instantiate `sigma_one_average_le_two_mul` at `Q = 10` and the prime-modulus Kluyver
budget at `(Q, s) = (4, 5)`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
