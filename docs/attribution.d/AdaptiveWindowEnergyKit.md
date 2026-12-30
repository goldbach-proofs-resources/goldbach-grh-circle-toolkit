# AdaptiveWindowEnergyKit

[Source](../../lean/GoldbachCircleToolkit/AdaptiveWindowEnergyKit.lean) · [Worked examples](../../lean/Examples/AdaptiveWindowEnergyKitDemo.lean)

## Inputs and conclusions

The namespace is `GoldbachCircleToolkit.AdaptiveWindowEnergy`. Values lie in any seminormed additive commutative group. For a finite output set I and signals f(i,k), let E bound the sum over I of squared prefix norms at each required grid point. Let Z bound the sum over I and 1 ≤ k ≤ X of squared entry norms. Each output independently chooses 0 ≤ lo(i) ≤ hi(i) ≤ X.

For a positive natural mesh m, `adaptive_interval_energy` proves

    intervalEnergy ≤ 8 floor(X/m) E + 8 (m-1) Z.

Only the positive grid indices 1 through floor(X/m) need prefix bounds. The remainder length is at most m-1. Step one has no point-energy cost; a mesh larger than X has no grid cost. Empty output sets and coincident endpoints are allowed. The coarse-grid theorem does not require E or Z to be positive.

If X, E and Z are positive and every prefix up to X has aggregate energy at most E, `optimized_interval_energy` chooses the natural mesh ceiling(sqrt(X E/Z)) and proves

    intervalEnergy ≤ 16 sqrt(X E Z).

The factor sqrt(X) is part of the bound. This is an energy transfer, with no claim of a logarithmic maximal inequality or an optimal constant.

## Disjoint output fibers

For `fiberProfile key f b k`, the entry is f(k) when key(k)=b and zero otherwise. `fiber_point_energy` bounds the entire fiber point energy by the original input sum of squared norms, paying each k at most once. The coarse and optimized fiber theorems use this bound automatically.

This avoids an additional multiplication by the number of outputs or by the number of possible endpoint choices. E and Z are aggregate hypotheses and may themselves depend on the output family. The result does not assert cancellation for arbitrary output-dependent weights.

The examples use residue classes key(k)=k mod q, independently chosen intervals, a square mesh X=L squared with unit energy budgets giving 16L, and step one without any point-energy hypothesis. The square-mesh example needs prefix estimates only at its grid points.

## Relation to existing work and scope

The coarse-grid idea is related to [PrimeRowCutoffKit](../../lean/GoldbachCircleToolkit/PrimeRowCutoffKit.lean), which transfers sums of row norms using a sparse remainder hypothesis. This module independently develops squared energies, an explicit point-energy remainder, and mesh optimization. No source code was copied or adapted from that module. The tail estimate reuses the public finite-sum Cauchy-Schwarz theorem in [SignedFoldedLagsKit](../../lean/GoldbachCircleToolkit/SignedFoldedLagsKit.lean). Interval splitting uses Mathlib's Finset.sum_Ioc_consecutive directly. Elementary norm and rounding helpers are private.

No new analytic assumptions, L-function hypotheses, or task-specific modules occur. Applying the tool to an arithmetic problem still requires proving its aggregate prefix and point bounds for the actual signal. This component does not prove the outstanding signed-correlation estimates in a Goldbach task.

## Attribution and license

Authored for hongwei-2026 with assistance from OpenAI gpt-6.1-sol. The adaptive estimates and example are original formalizations built on Mathlib and the existing pure-Mathlib SignedFoldedLagsKit. The target toolchain is Lean 4.36.0 with only propext, Classical.choice and Quot.sound allowed in the transitive axiom audit.

Released under the repository [Apache-2.0 license](../../LICENSE).
