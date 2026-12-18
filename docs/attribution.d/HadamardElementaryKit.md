# Attribution Shard: `HadamardElementaryKit`

- **Component paths**: `lean/GoldbachCircleToolkit/HadamardElementaryKit.lean` and
  `lean/Examples/HadamardElementaryKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving the
  elementary Hadamard-product machinery, released under Apache-2.0.
- **Content**: the module is in the namespace `GoldbachHadamard` and contains:
  * `summable_dyadic_log` : the dyadic majorant `∑ (j+2)/2^j` (used to deduce
    `∑ 1/‖ρ‖² < ∞` from a zero count `O(R log R)`);
  * `hadamard_term_eq`, `norm_hadamard_term_le`, `summable_hadamard_term` : the elementary
    `1/(z - ρ) + 1/ρ` summand bound `O(1/‖ρ‖²)` and its summability;
  * `multipliable_weierstrassFactor_one` : `Multipliable (fun i => E₁ (z / ρ i))` from
    `∑ 1/‖ρ i‖² < ∞` (and `2‖z‖ ≤ ‖ρ i‖`, `ρ i ≠ 0`);
  * `tprod_ne_zero_of_summable` : the canonical product is nonzero;
  * `logDeriv_tprod_eq_deriv`, `logDeriv_eq_of_hadamard_product` : the logarithmic derivative
    of a Hadamard product,
    `logDeriv Λ z = a + ∑'_i (1/(z - ρ i) + 1/ρ i)`.
  The module contains no Goldbach statement, no platform task proof and no third-party
  mathematical source.
- **Sources and duplicate check**: the elementary factor `E₁ = (1 - z) exp z`, its norm
  estimate, zero set and logarithmic derivative are **imported** from
  `GoldbachCircleToolkit.ZetaCriticalLineHadamardKit`
  (`ZetaZeroDensityFoundation.weierstrassE1`, `weierstrassE1_norm_sub_one_le`,
  `weierstrassE1_eq_zero_iff`, `weierstrassE1_logDeriv`); this module does not redefine the
  factor. The new content is the Hadamard-term estimates, the canonical-product convergence
  and nonvanishing results, and the Hadamard log-derivative assembly. A keyword search of
  `lean/` for `hadamard_term_eq`, `norm_hadamard_term_le`, `summable_hadamard_term`,
  `multipliable_weierstrassFactor_one`, `tprod_ne_zero_of_summable`,
  `logDeriv_eq_of_hadamard_product` and the namespace `GoldbachHadamard` found no existing
  module covering these statements.
- **Generation and review statement**: generation model: deepseek-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement check against the intended Hadamard-step
  statements, a local compile of the module with Lean 4.36.0 and Mathlib `fc4f59e`, and a
  check of the reported `#print axioms` output (all declarations depend only on `propext`,
  `Classical.choice`, `Quot.sound`). The submitter is responsible for the content.
