# ForbiddenSpectrumKit

Convert a signed phase sum on the support into a reciprocal block-size contribution plus exact squared deviations. Obtain a variance lower bound from forbidden outcomes.

[Lean module](../../lean/GoldbachCircleToolkit/ForbiddenSpectrumKit.lean) · [Worked example](../../lean/Examples/ForbiddenSpectrumKitDemo.lean)

Take a finite complex table Z and a nonempty frequency block of size n.
Suppose ψ has unit modulus and the sum over frequencies of χ(a,i)ψ(a,x)
equals a fixed real sign s wherever Z(i,x) is nonzero.
Write U(x) = ∑ᵢ Z(i,x) and V(a,x) = ∑ᵢ Z(i,x)χ(a,i).
`PrimitiveBridge.identity` gives

    ∑ₐₓ |V(a,x)|² = (∑ₓ |U(x)|²)/n + ∑ₐₓ |V(a,x)ψ(a,x) − s U(x)/n|².

`LocalProduct.product_deleted` obtains a sign by deleting the constant
entry from each zero-sum alphabet. The example sums over blocks of
different sizes on the same input and retains every squared deviation.
`SieveBudget.centered` keeps the factor (1−ε)² after a relative loss ε ≤ 1.

For probability weights and a vector family vanishing off a set of
mass p, `ForbiddenGain.gain` gives p times the variance at least
(1−p) times the squared norm of the mean, including p = 0.
`SplitGain.bias` handles binary refinements. `RevealGain.reveal` removes
one product factor without division. `TwoFold.gate` uses a supplied
Parseval identity and comparison on selected frequencies with a factor
of two. `CollisionPrice.average` averages weighted tests without paying
their count. Application-specific phase identities, upper bounds on
twisted energy and collision estimates must be supplied separately.

## Attribution

ZanyDReam, Apache-2.0. The project developed the original Lean code and
worked example with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
uses the standard kernel axiom allowance. Both `RevealGain.variance`
and `ForbiddenGain.gain` use `WeightedCovariance.weighted_centering_identity`
from [WeightedCovarianceKit](../../lean/GoldbachCircleToolkit/WeightedCovarianceKit.lean)
with unit total weight and zero shift. `SplitGain.centered_gain` applies
the same module’s `weighted_pairwise_variance_identity` on a two-point set.
No independent human verification is claimed.
