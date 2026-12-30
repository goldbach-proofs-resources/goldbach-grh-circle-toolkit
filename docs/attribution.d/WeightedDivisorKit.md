# WeightedDivisorKit

Transform complex weights on a finite set of positive moduli between divisibility tests and Ramanujan sums using a finite divisor cover.

[Lean module](../../lean/GoldbachCircleToolkit/WeightedDivisorKit.lean) · [Worked example](../../lean/Examples/WeightedDivisorKitDemo.lean)

Use `weighted_moebius` when inversion data are available only on the
cover. For a divisibility test at a natural frequency k, `ramanujan`
assigns each modulus r the sum of w(d)/d over selected multiples d.
The inner Ramanujan sum is expressed by its divisor formula.
Conversely, `complete_rows` collects arbitrary weighted Ramanujan sums
by common divisors of the modulus and k. The input set can have gaps.
The cover must contain every divisor of every selected modulus.

For b > 1 and d coprime to b, `Block.center` subtracts a common
complex offset from all amplitudes on the divisors a of b under the
weights μ(da). The demo uses `Block.norm_le_sum` after reversing the
transform at a multiple of b. The resulting bound sees only deviations
from the chosen offset.

## Attribution

The proof uses classical Möbius inversion, Ramanujan sums and finite summation in reversed order.

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
