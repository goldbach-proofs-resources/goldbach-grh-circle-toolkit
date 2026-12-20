# HolomorphicContactKit

Control a directional derivative at a local maximum of a harmonic correction plus a squared norm minus a quadratic penalty.

[Lean module](../../lean/GoldbachCircleToolkit/HolomorphicContactKit.lean) · [Worked example](../../lean/Examples/HolomorphicContactKitDemo.lean)

Use `norm_deriv_sq_le_of_isLocalMax_harmonic` along a complex line.
At a local maximum of u(w) + ‖F(w)‖² - s‖x + w y‖² at zero, with
u harmonic and F analytic there, the derivative satisfies
‖F′(0)‖² ≤ s‖y‖². No finite-dimensionality or completeness assumption
on the inner product spaces is needed.

The logarithmic contact theorem `norm_sq_le_of_log_contact` accepts a
local lower support touching the potential at zero. Its vector term
a + w b - w² R(w) permits an analytic correction. The scalar factor d
inside the log must be analytic and nonzero at zero. The theorem supplies
the bound for b. For rectangular complex matrices,
[SchurSupportKit](SchurSupportKit.md) constructs such a support and
[TripleCompressionKit](TripleCompressionKit.md) applies this theorem.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses the maximum modulus principle, local harmonic conjugates and first difference quotients.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
