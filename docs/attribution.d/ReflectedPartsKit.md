# ReflectedPartsKit

Contributed by @dhw1225 under Apache-2.0. The Lean proofs and examples
were written with OpenAI GPT-6 using Codex.

These are original formalizations of summation and integration by parts
after reflection. In the discrete formula the product telescopes along
oppositely directed grids. In the continuous formula the chain rule gives
a minus sign that disappears when the second term moves across the
equality. Retaining both endpoint terms allows nonzero boundary values.

The only dependency is Mathlib. The main ingredients are
`Finset.sum_range_sub`, `Finset.sum_range_reflect`,
`ContinuousLinearMap.hasDerivAt_of_bilinear`,
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` and
`intervalIntegral.integral_comp_sub_left`.

The examples use an integer ramp and a quadratic paired with the real
exponential. Both formulas work without commuting the two factors.
