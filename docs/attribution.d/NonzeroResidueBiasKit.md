# NonzeroResidueBiasKit

Separate the contribution of a nonzero-residue mean and control the remainder over many tests.

[Lean module](../../lean/GoldbachCircleToolkit/NonzeroResidueBiasKit.lean) · [Worked example](../../lean/Examples/NonzeroResidueBiasKitDemo.lean)

For a modulus d > 1 and a unit multiplier, `Centering.mean` computes
the mean of a weighted character sum over the d−1 nonzero residues.
It equals (d times the weight on multiples of d minus the total weight)
divided by d−1. Nonzero nonunits are included. The demo checks d = 4
for unit mass at one. The sum over the three arguments is −1.

`Centering.split_fibres` first collects coefficients by nonzero labels.
`Centering.centered_energy` gives the exact energy removed by centering.
`Tests.residual_sq` bounds the square of the sum of absolute errors by
the product of global centered energy budgets A and B. With a gap h > 0
between observations and predictions, `Tests.exceptional_sq` bounds
the exceptional row count times h by the square root of AB.

`Tests.uniform_trim` fixes the discarded rows using only the first
factors of a separated bound. A positive threshold b and total weight
at most L give discarded count at most L/b and retained energy at most
bLD for a test with second-factor budget D. `SubsetTests.energy_on_le`
instead pays a harmonic factor for a bound on every nonempty subset.

For reconstruction, `ExclusiveSupport.row`, `ExclusiveSupport.total`
and `ExclusiveSupport.energy` use nonempty exclusive blocks and one
nonempty outside block. General overlapping supports need another
argument. `RightInverse.exists_lift` applies if an approximate right
inverse is already available with error factor strictly below one.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
