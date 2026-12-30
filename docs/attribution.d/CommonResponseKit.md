# CommonResponseKit

Use a common complex center to turn fitting gains into mixture energy, separation and stability bounds. Polynomial approximation and evaluation spaces control the number of parameters.

[Lean module](../../lean/GoldbachCircleToolkit/CommonResponseKit.lean) · [Worked example](../../lean/Examples/CommonResponseKitDemo.lean)

For a test T, `CommonCenter.disk` chooses the center conjugate(T)/√(1+|T|²).
Every |F| ≤ 1 then satisfies Re(FT) + |F−center| ≤ √(1+|T|²).
Under probability weights, a gain g > 0 after deducting the fitting
error forces average test energy at least 2g + g². For tests also
in the unit disk, `CenterStability.near_optimal` controls the
modulus and projection losses with constant 5.

Use `WeakGram.expand` and `WeakMixture.gram_le` on an equal mixture
of n labels to get n(2g + g² − c) ≤ 1−c when the Gram diagonal is
at most one and the other entries are at most c. The demo derives
this directly from the common-center fitting hypotheses. Division
requires a positive gap. The stronger `WeakMixture.sharp_excess`
needs 0 ≤ c ≤ 1 and a response bound for every probability mixture.
It yields ∑ max(2δᵢ−c, 0) ≤ 1−c.

`Newton.error` approximates the reciprocal square root of 1−x on
[0, 1/2] with one-sided error at most 2(1/2)^(2^n).
The second demo gives its disk substitution. For polynomials in M variables,
`PolynomialSpace.column_space` puts all evaluation columns of degree
at most D in dimension at most (M+1)^D. The product version requires
the per-factor budgets (M+1)^(4Dₚ) ≤ p and product of indices at most L,
including repetitions. It gives dimension to the fourth power at most L.
Such degree budgets must be checked for the chosen approximation.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
for this project with OpenAI Codex (GPT-6.3 Astra). No mathematical
priority is claimed. No third-party proof code was copied or adapted.
The module imports only Mathlib and uses only the standard kernel axiom
allowance. No independent human verification is claimed.
