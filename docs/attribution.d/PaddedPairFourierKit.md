# PaddedPairFourierKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/PaddedPairFourierKit.lean) and [examples](../../lean/Examples/PaddedPairFourierKitDemo.lean) under Apache-2.0. These original proofs use Mathlib and introduce no extra axioms. OpenAI GPT-6 assisted through Codex. Human proof review is pending.

For finite sets of natural exponents, `weighted_pairs` recovers a coefficient of the product of two polynomials by sampling roots of unity. The sample count exceeds the target and every possible exponent sum. This keeps distinct sums from contributing to the same residue. The theorem `split_pairs` lets the caller group the samples in two blocks. Both use the full sample count for normalization. With unit weights, `pair_count` gives the cardinality of the ordered pairs.
