# ShiftedPrimeFiberKit

Project solutions of two signed shift equations onto cofactors and recover logarithmic weights from squarefree linear forms.

[Lean module](../../lean/GoldbachCircleToolkit/ShiftedPrimeFiberKit.lean) · [Worked example](../../lean/Examples/ShiftedPrimeFiberKitDemo.lean)

For d = p′ − p and h = p′w − pv, elimination gives dw − h = (v − w)p.
If v differs from w, two distinct primes in the same fiber force their
product to divide a nonzero integer. Use `unique_of_lt` with a strict
product bound or `card_eq_image` with |dw − h| ≤ n and p > √n.
The shifted factor p′ can be composite. Neither result needs squarefreeness.

`cut` removes one logarithm per distinct prime divisor at most D.
For squarefree x ≤ D² and a prime p > D dividing x, `cut_eq_log`
returns log p. Repeated small factors can leave a residual, so this
identity requires the stated squarefreeness assumption.

Under these conditions on x = |dw − h|, `sum_log_eq_image` replaces
the sum of f(w) log p over solutions by a sum over distinct w with
weight f(w) times the cut. The identity permits signed real f.
The demo sets d = 0 and enlarges the projected set for unit weights,
using nonnegativity of the prime logarithms.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. The module imports only Mathlib and uses only the
standard kernel axiom allowance. No independent human verification is claimed.
