# GramComparisonKit

Average Bessel bounds from one-sided synthesis comparisons at the analysis coefficients. A square-summable error pairs with the fourth moments of the test vectors.

[Lean module](../../lean/GoldbachCircleToolkit/GramComparisonKit.lean) · [Worked example](../../lean/Examples/GramComparisonKitDemo.lean)

Use bessel_of_comparison when the synthesis energy for the observed
family is bounded by the comparison energy plus e(x) times the squared
coefficient norm. Check this only at coefficients formed by pairing
the observed family against u(x). The comparison vectors may live in
a different complex inner product space. Their absolute Gram row sums
must be bounded by B. The analysis energy is then at most

$$ B ∑_x ‖u(x)‖² + (∑_x e(x)²)^{1/2}(∑_x ‖u(x)‖⁴)^{1/2}. $$

The demo uses unit test vectors and row bounds B + e(x) to express the
error in terms of the size of the sample and the squared error sum.
The theorem does not supply the comparison inequality.

Blend.decorrelate gives ηD + E under a probability envelope with largest
atom at most η, diagonal bound D and off-diagonal bound E. Sample.weighted
charges Cδ for covariance bounded by C on symmetric neighborhoods of
mass at most δ and zero elsewhere. Blocks.overlap uses one factor of
the reuse count. Coherence.rows removes the exact weighted diagonal
allowance from a lower bound obtained only after averaging over rows.
[DirectedGramDeletionKit](../../lean/GoldbachCircleToolkit/DirectedGramDeletionKit.lean)
instead charges removed ordered pairs through their endpoint energies.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example developed
with OpenAI Codex (GPT-6.3 Astra). No third-party proof code was copied or
adapted. The module imports only Mathlib. No mathematical priority or
independent human verification is claimed.
