# CyclicSupportEnergyKit

Turn support intersections into Gram bounds, including periodic support grids and one-sided Fourier estimates.

[Lean module](../../lean/GoldbachCircleToolkit/CyclicSupportEnergyKit.lean) · [Worked example](../../lean/Examples/CyclicSupportEnergyKitDemo.lean)

For a complex matrix, assign each column a support S and a nonnegative
coefficient bound L. The absolute Gram entry for columns b and c is
bounded by |S(b) ∩ S(c)| L(b)L(c). A positive test vector bounding the
row sums of this matrix by K times itself gives a squared norm bound K
via `SupportBound.synthesis`. For K ≥ 0, `SupportBound.analysis` gives
the same bound on the transpose via
`HermitianForm.finite_finset_duality`. No orthogonality is assumed.

`FrequencyGrid.card_inter_gcd` computes the overlap of two torsion
grids of periods d and e in a cyclic group of order R > 0. It is
gcd(gcd(d,e),R), and reduces to gcd(d,e) when d divides R.
`SupportedKernels.gcd_energy` combines the latter rule with an input
sampling bound D to obtain the product KD, with K the weighted gcd
row bound in that application. A coefficient envelope and D must
both be supplied.

`PeriodicEnvelope.zmod_weighted_le` uses the normalized forward
transform of a nonnegative envelope and permits signed sample weights.
`Denominator.energy_le` charges each frequency once per containing
block. `Packets.deleted_packet_lower` separates the missing constant
coefficient of a one-sided triangular sum, costing N/2 per unit weight.

The demo treats periods four and six in a cyclic group of order twelve.
The off-diagonal overlap is two and the largest row sum is eight.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports HermitianFormKit and
LargeSieveDispersionKitCore, using the standard kernel axiom allowance.
The column kernel uses the latter kit's gramEntry on the transpose.
The private energy expansion takes the real part of its
bilinear_dispersion_energy_eq.
No independent human verification is claimed.
