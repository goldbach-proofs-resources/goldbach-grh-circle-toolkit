# Independent Lean audit of the CubicMomentResearch snapshot

This audit covers the ten Lean files linked or referenced by [toolkit issue #72](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/72), at [CubicMomentResearch commit 14e25d1](https://github.com/Flatseafly/CubicMomentResearch/tree/14e25d1cbc73c609448118bc7ccd6fa5f99726c0/Lean).

Each file compiled independently with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The toolkit verifier's Lean.collectAxioms pass checked 211 declarations, including private and generated declarations. All dependencies were in the standard set of propext, Classical.choice, and Quot.sound. Cut5b31165d emitted an unused-variable warning.

| Module | Public | Auxiliary |
|---|---:|---:|
| CubicChordFiniteDiff | 7 | 8 |
| Cut5b31165d | 1 | 0 |
| FourDistinctBlockSpectrum | 23 | 7 |
| ParametricBlockChordSplit | 38 | 12 |
| RatioChordAndGcdBudget | 8 | 0 |
| Rounds30to32Core | 5 | 10 |
| Rounds33to34Core | 4 | 36 |
| Rounds35to40Core | 17 | 0 |
| ThreeMomentDivisorBound | 9 | 3 |
| TwoMomentSumDivisorBound | 16 | 7 |

The two moment files' divisor subpower estimates overlap [ArithmeticDivisorConstantsKit](../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean). The two-moment result counts oriented chord quadruples. [CubicPairSumFiberKit](../../lean/GoldbachCircleToolkit/CubicPairSumFiberKit.lean) fixes the sum and cubic value of a pair. The three-moment result counts four distinct endpoints with prescribed differences of the first three power sums. [CubicLayerDivisorKit](../../lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean) instead counts layers of triples. The audit checks the conditional reference signature as stated, including its remaining hypothesis h2.

The separately contributed [TernaryCubicAnisotropyKit](../../lean/GoldbachCircleToolkit/TernaryCubicAnisotropyKit.lean) credits the public C3 candidate from issue #72. The request to confirm the redistribution license of the external Lean files remains open. This audit links to the fixed public source and records independently generated verification results.
