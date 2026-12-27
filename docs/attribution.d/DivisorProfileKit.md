# DivisorProfileKit

Factor weighted least-common-multiple kernels, retain complex cancellation and control overlapping divisor clusters.

[Lean module](../../lean/GoldbachCircleToolkit/DivisorProfileKit.lean) · [Worked example](../../lean/Examples/DivisorProfileKitDemo.lean)

For positive indices use `DivisorKernel.kernel_eq` with g positive, g(lcm)g(gcd) = g(a)g(b) and a divisor sum of J equal to n/g(n). The demo specializes to g = 1 with Euler's totient. Signed J is allowed for the entry identity. The real square-root feature representation in `ProfileGram.lcm_sum_eq` requires nonnegativity on the selected divisor cover.

`DivisorGram.divisor_eq` allows complex divisor weights. Its totient specialization `DivisorGram.gcd_eq` evaluates the gcd form. `ClusterTail.divisor_tail_le` bounds selected tails using incidence counts, without disjointness. `ProfileDual.response_sq` needs an input estimate on the combined row. `SignWitness.exists_net` selects one sample for all positions from a bounded orthogonal sign system and deducts an external cost. None of these steps supplies an arithmetic asymptotic.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. The lcm energy uses `LargeSieveDispersion.bilinear_dispersion_energy_eq`.
Cluster estimates use `SignedFoldedLagsKit.SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm`.
The module uses only the standard kernel axiom allowance.
No independent human verification is claimed.
