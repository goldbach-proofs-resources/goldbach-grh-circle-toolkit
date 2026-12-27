# CofactorPhaseKit

Reindex prime incidences by cofactors and expand reciprocal degrees into cyclic twists of bounded total coefficient norm.

[Lean module](../../lean/GoldbachCircleToolkit/CofactorPhaseKit.lean) · [Worked example](../../lean/Examples/CofactorPhaseKitDemo.lean)

`PrimeSplit.prime_split` separates unmarked inputs and distributes each marked complex value over its selected prime divisors. Supply a local factorization at p times m and exclude squares of the selected primes. The resulting denominator is one plus the marked degree of m.

`DegreePhase.degree_transfer` transfers the reciprocal to twists at the product, provided the degree adds locally and its input values are below the positive modulus N. `DegreePhase.coeff_l1_sq` bounds the squared sum of coefficient moduli by 2, uniformly in N. No estimate on the resulting twisted sums is supplied.

For comparison, `RoughTail.residual` gives an exact short-divisor residual when B(1) = 1, B vanishes from 2 through R and 0 < a ≤ NR. `FactorBudget.weighted` prices a supplied block factorization with a separate quadratic residual. The examples check the cutoff endpoint and show how a uniform bound B on twisted sums gives a squared bound of 2B² on the original sum.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. The coefficient energy uses `CyclicDftMask.parseval` from `CyclicDftMaskKit`.
The module uses only the standard kernel axiom allowance.
No independent human verification is claimed.
