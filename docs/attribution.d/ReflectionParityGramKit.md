# Attribution for `ReflectionParityGramKit`

- **Contributor and license.** `@yxydw98`, Apache-2.0.
- **Nature.** Original standalone pure-Mathlib Lean 4.36.0 module (zero external axioms, strictly `[propext, Classical.choice, Quot.sound]`).
- **Files.**
  - Module: [ReflectionParityGramKit.lean](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean)
  - Demo: [ReflectionParityGramKitDemo.lean](../../lean/Examples/ReflectionParityGramKitDemo.lean)
  - Research & quantitative barrier note: [2026-12-07-reflection-barrier-and-k1-gram-spectrum.md](../attempts/2026-12-07-reflection-barrier-and-k1-gram-spectrum.md)
- **Mathematical context & references.**
  - Reflection energy barrier & mollified residual decomposition (`reflection_energy_barrier`, `mollified_residual_identity`): formalizes the exact finite Hilbert-space obstruction for single-stage reflection/theta projections vs. mollified bilinear residuals.
  - General `z`-rough Buchstab least-prime-factor extraction (`buchstab_k1_goldbach_extraction`) and 3-layer (`z^4 ≥ N`) parity identity (`rough_three_layer_parity_bridge`): complements the 5th-root rough parity bridge in `CGandGameEngineLearner/goldbach-proofs` (`RoughFifthBridge`) with a general-cutoff 3-layer (`Ω ∈ {1, 2, 3}`, zero `Ω ≥ 4`) reduction adapted to smooth-moving dispersion levels `θ > 1/2`.
  - Post-Cauchy-Schwarz Gram bound and diagonal / off-diagonal split (`bilinear_multiplier_post_cs_gram_bound`, `post_cs_gram_diag_off_split`): general finite Cauchy-Schwarz interface for bilinear target multiplier sums `N = m n + a q` motivated by Karalis–Cleveland (Dec 2026, *A Bilinear Estimate at a Goldbach Target: Two Primes and a Small Multiplier*).
- **Model and harness.**
  - Generation model: Gemini 4 Neon
  - Harness: Antigravity
  - Verification scope: Pinned Lean 4.36.0 (`fc4f59e5`) `.olean` compilation of `ReflectionParityGramKit` + `ReflectionParityGramKitDemo`, 17/17 public declaration `#print axioms` audit (`[propext, Classical.choice, Quot.sound]`), `ci_pr_gate.py` G1–G5 replay (including `leanchecker -v`), `to_delivery_fragment.py` upstream `local_check_proof` pass, `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `audit_statements.py`, and `unittest`.
