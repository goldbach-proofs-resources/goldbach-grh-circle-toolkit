# SignedMomentTailKit

Bound signed threshold events from below and complex projection events from above on finite measure spaces using first and second moments.

[Lean module](../../lean/GoldbachCircleToolkit/SignedMomentTailKit.lean) · [Worked example](../../lean/Examples/SignedMomentTailKitDemo.lean)

Use `tail_bound` for a real integrable function with integrable square.
A lower integral bound D at least T times the total mass and an upper
second moment B imply that B times the mass strictly above T dominates
the square of the excess. The threshold T must be nonnegative.

For a complex split R = U + L, `upper` bounds the mass at norm at least
T > 0 by 2A/T + B/T² using the integral A of the norm of U and the
integral B of the squared norm of L, or upper bounds for those integrals.
The pointwise step uses (T − ‖L‖)² ≥ 0 on the event.
`phase_upper` applies this at T = εV for simultaneous amplitude at least
V and absolute real correlation at least ε times squared amplitude.
Supply measurability of the relevant scalar threshold events.

The demo projects R onto a fixed complex direction of norm at most one
and combines both bounds to constrain every decomposition of R.

## Attribution

The proof uses the second moment method, a quadratic discriminant and the triangle inequality.

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
