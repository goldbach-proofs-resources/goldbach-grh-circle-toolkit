# Attribution Shard: `BetaHalfLineKit`

- **Component paths**: `lean/GoldbachCircleToolkit/BetaHalfLineKit.lean` and
  `lean/Examples/BetaHalfLineKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving the
  half-line Beta integral, released under Apache-2.0.
- **Content**: for `0 < a` and `0 < b`,
  `∫ x in (0, ∞), x ^ (a - 1) / (1 + x) ^ (a + b) = B(a, b)`, with the `B(a, b)` value
  expanded in `Real.Gamma`, the `(0, 1)` Beta integral identified with `ProbabilityTheory.beta`,
  and the `b = 1 - s` corollary
  `∫ x in (0, ∞), x ^ (s - 1) / (1 + x) = π / sin (π * s)` for `0 < s < 1`. The module contains
  no Goldbach statement, no platform task proof and no third-party mathematical source.
- **Sources and duplicate check**: the only inputs are Mathlib lemmas
  (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`, `Complex.betaIntegral` and its
  convergence lemma, `ProbabilityTheory.beta_eq_betaIntegralReal`, `Real.Gamma_mul_Gamma_one_sub`,
  the `Real.rpow` arithmetic API). No third-party source was copied. A keyword search of
  `lean/` for `BetaIntegral`, `ProbabilityTheory.beta` and `Complex.betaIntegral` found no
  existing module covering this identity, so the closest modules are the analysis kits that
  change variables or evaluate improper integrals, not a duplicate of this one.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement comparison against the intended identity,
  an independent re-run of the compile, and an axiom audit. The submitter
  (@Dr-HeartBeat) is responsible for the content.
