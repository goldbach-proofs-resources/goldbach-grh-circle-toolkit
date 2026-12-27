# JointWidthKit

Dual certificates for finite families of complex subspace distances, cluster prices and simultaneous approximation.

[Lean module](../../lean/GoldbachCircleToolkit/JointWidthKit.lean) · [Worked example](../../lean/Examples/JointWidthKitDemo.lean)

`JointDistance.joint_iff` tests a bound B ≥ 0 on the sum of squared distances by all unit-ball annihilators and nonnegative real coefficients. Phase alignment attains each distance on the dual side, including for nonclosed subspaces. Primal approximation uses a strictly positive tolerance in `SubspaceDistance.exists_approx`.

The demo combines a common synthesis bound and `ClusterPrice.price_le` to pay the squared norm of the cluster totals. `SharedSphere.exists_preimage` handles simultaneous targets by support inequalities on a compact convex image in a real inner product space. Its hypotheses include all directions.

For lower bounds `Leverage.distance_of_leverage` charges d/τ for downweighted coordinates and needs a supplied annihilator certificate. `Majority.table_count` converts subset bounds and clipping errors into a count of failed projections. It does not estimate those subset bounds.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. Weighted clipping uses `ClassMassPerturbations.clip` and `ClassMassPerturbations.clip_mem`.
The module uses only the standard kernel axiom allowance.
No independent human verification is claimed.
