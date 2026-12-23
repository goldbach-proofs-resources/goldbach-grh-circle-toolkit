# ClippedAllocationKit

Construct an optimal capped allocation under energy and mass budgets and a matching one-price upper certificate.

[Lean module](../../lean/GoldbachCircleToolkit/ClippedAllocationKit.lean) · [Worked example](../../lean/Examples/ClippedAllocationKitDemo.lean)

Use `exists_optimal` with nonnegative rates r, caps c, energy budget ε
and total mass M. For any competitor a ≥ 0 under both budgets, the
reward ∑ min(a,c) is bounded by min(M, με + ∑ c max(0,1-μr)).
The theorem constructs a price μ ≥ 0 and a capped optimizer attaining
this bound. Tied rates, zero rates, zero budgets and empty types are
allowed. `threshold_certificate` also accepts a proposed break-even
level. The example has one full, one partially filled and one empty bin.

Related tools are [BalancedAllocationKit](../../lean/GoldbachCircleToolkit/BalancedAllocationKit.lean)
for retaining mass at a target weight and [LinearProgramPackingDualityKit](../../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean)
for general packing duality. The interface here solves the finite clipped
objective directly with two budgets and a scalar price.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses fractional knapsack, pricing and complementary slackness.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
