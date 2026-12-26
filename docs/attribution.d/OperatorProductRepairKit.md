# OperatorProductRepairKit

Bound products of approximate operators by comparing with a commuting family that annihilates the input.

[Lean module](../../lean/GoldbachCircleToolkit/OperatorProductRepairKit.lean) · [Worked example](../../lean/Examples/OperatorProductRepairKitDemo.lean)

For each summand choose a factor that kills it. The choices may differ.
`FewDefects.few` finds such a factor when the list contains more distinct
axes than the allowed number of exceptions per summand. The reference
maps commute, so the full product kills the linear combination.

`productErrorDemo` combines this cancellation with
`Telescoping.annihilated`. For contractions Q and R with every Q commuting
with every R and the R family commuting internally, the norm of the
observed product is at most the sum of the individual error bounds at
the initial vector. Repeated axes each contribute to this sum. For an
operator bound B ≥ 1 the general lemma charges B to the power of the list
length. Without the commutation hypotheses, pointwise initial errors
alone need not bound the product error.

`LocalRepair.vanish` subtracts a finite-rank reconstruction on a subspace.
For m terms with vector norms at most C and coefficients bounded by the
input norm, `LocalRepair.norm_bound` gives 1 + mC for a repaired contraction.
Check commutation separately after repair. The other examples bound the
number of spectral values above a threshold and remove the initial
boundary term from summation by parts when coefficients sum to zero.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
by this project with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
