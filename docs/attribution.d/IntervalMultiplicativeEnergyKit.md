# Attribution for `IntervalMultiplicativeEnergyKit`

- **Contributor and license.** `wuyichao71`, Apache-2.0.
- **Module and example.** [IntervalMultiplicativeEnergyKit.lean](../../lean/GoldbachCircleToolkit/IntervalMultiplicativeEnergyKit.lean) and [IntervalMultiplicativeEnergyKitDemo.lean](../../lean/Examples/IntervalMultiplicativeEnergyKitDemo.lean).
- **Sources.** The divisor-sum and interval-energy bounds are classical (Dirichlet). The three-exponent Hölder step and the fiber regrouping follow the shape of the bilinear Kloosterman argument in Bag–Shparlinski ([arXiv:2111.07311](https://arxiv.org/abs/2111.07311)). The lemmas were extracted from the contributor's work on the bilinear Kloosterman task (problem-repository discussion #8992). The module uses only Mathlib and Mathlib's `Real.inner_le_Lp_mul_Lq_of_nonneg` and `harmonic_le_one_add_log`.
- **Model and harness.** Claude (Claude Code) assisted the formalization. The pinned Lean compiler and declaration axiom audit provide the verification evidence.
