# TensorAdelicSoftMaxKit

## Summary

`GoldbachCircleToolkit.TensorAdelicSoftMaxKit` provides 20 self-contained, unconditional, pure-Mathlib (`import Mathlib` only) algebraic and analytic building blocks distilled from the three foundational mathematical tool preprints in OpenAI's December 12, 2026 release (`openai/math`, Family 382: *Arithmetic tensor geometry*, *Adelic comparison for tensors and Hodge filtrations*, and *Monodromy and algebraic relations among periods* — complementing the prose-only literature digests in PR `#637`).

None of the unrefereed conjectures, external axioms, or upstream proof bodies are assumed or imported. Every theorem is independently proved in Lean 4.36.0 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) so that Goldbach, Erdős, additive-combinatorics, and Diophantine tasks can reuse the elementary quantitative cores directly:

1. **Soft-max (`log-sum-exp`) direct-sum combinators** (`softMax`, `finsetSoftMax`):
   - Commutativity (`softMax_comm`), associativity (`softMax_assoc`), monotonicity (`softMax_mono`), and positive homogeneity (`softMax_scale`).
   - Sharp two-sided bounds `max a b < softMax w a b ≤ max a b + w * Real.log 2` (`max_lt_softMax`, `softMax_le_max_add_log_two`).
   - Finite-set $n$-ary GHZ rule `finsetSoftMax w s 0 = w * Real.log s.card` (`finsetSoftMax_const_zero`) and $n$-ary sandwich `f i ≤ finsetSoftMax w s f ≤ M + w * Real.log s.card` (`le_finsetSoftMax`, `finsetSoftMax_le_add_log_card`).
2. **Dual-error noise threshold & linear stability** (`criticalNoiseThreshold`):
   - Exact equivalence `1 + ε / √(1 - ε²) < 2^q ↔ ε < (2^q - 1) / √(1 + (2^q - 1)²)` for `0 ≤ ε < 1`, `q > 0` (`noise_ratio_lt_two_rpow_iff`), with `0 < criticalNoiseThreshold q < 1` and `criticalNoiseThreshold 1 = 1 / √2`.
   - Linear rearrangement of the dual-error planar cost lower bound (`dual_error_cost_lower_bound`).
3. **Euclidean $\mathrm{CAT}(0)$ Bruhat–Tits midpoint identity & contraction**:
   - Exact identity `‖z - (1/2)•(x + y)‖² = (1/2)‖z - x‖² + (1/2)‖z - y‖² - (1/4)‖x - y‖²` in any real inner-product space (`euclid_cat0_midpoint_eq`, `euclid_cat0_midpoint_le`).
4. **Finite-place adelic product-formula balance**:
   - Bounding the Archimedean total `∑_{v ∈ sInf} φ v` by the finite-place defect sum `∑_{v ∈ sFin} d v` (with optional Hodge/filtration shift `H`) whenever `∑_{v ∈ sInf ∪ sFin} φ v ≤ H` and `φ v + d v ≥ 0` on `sFin` (`adelic_product_formula_arch_le`, `adelic_product_formula_with_shift`).
5. **Monodromy / group-orbit vanishing transfer**:
   - Pure algebraic orbit-invariance transfer (`orbit_vanishing_transfer`, `orbit_vanishing_iff`): any family of relations invariant under `G`-translates vanishes on the entire group orbit `MulAction.orbit G x`.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; Mathlib only.

This kit was written from scratch in this repository with no proof bodies copied from external repositories. It bridges the gap left by Wave 7 literature PR `#637` (which indexed the Family 382 preprints as `VERIFIED_WITH_CAVEATS` digests with zero `.lean` additions) by extracting strictly unconditional, kernel-verified primitives suitable for both Goldbach explicit-bounds / smoothing workflows and broader multi-conjecture tasks.

## Relation to nearest kits and digests

- Complements the literature digests `docs/literature/digests/openai-2026-arithmetic-tensor-geometry.md` and `docs/literature/digests/openai-2026-adelic-tensor-comparison.md` (which remain `VERIFIED_WITH_CAVEATS` / `HIGH_RISK_PREPRINT_OR_AI`).
- Does not duplicate any existing kit in `lean/GoldbachCircleToolkit/` (verified zero symbol collisions via repo-wide search).
- Companion demo file: `lean/Examples/TensorAdelicSoftMaxKitDemo.lean`.

## Verification

- Locally compiled both `lean/GoldbachCircleToolkit/TensorAdelicSoftMaxKit.lean` and `lean/Examples/TensorAdelicSoftMaxKitDemo.lean` under Lean 4.36.0 (`leanprover/lean4:v4.36.0`) with Mathlib; verified zero `sorry`, zero warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Passed `scripts/audit_statements.py`, `scripts/check_guards.py`, `scripts/check_tool_catalog.py`, `scripts/check_links.py`, and `.github/scripts/main_guard.py`.
