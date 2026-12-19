# GaussianCubicMomentsKit

## Provenance and license

Adapted and extracted from the general Gaussian calculation in AaronZhu-dev's
accepted proof [BesselKuznetsovTransformDecay](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8bbdc349625266369240ad0bb3e9316d6b7b6516/lean/Conjectures/SieveParity/BesselKuznetsovTransformDecay.lean).
Upstream commit: `8bbdc349625266369240ad0bb3e9316d6b7b6516`.
The proof excerpt was originally written by AaronZhu-dev with Codex assistance;
this is an extraction of that existing code rather than an independent rewrite.

Copyright (c) 2026 AaronZhu-dev.
Released under Apache 2.0 license as described in the file LICENSE.
Author: AaronZhu-dev.

The excerpt has no additional upstream file-specific copyright/license notice.
Only the general Gaussian moment lemmas are included. They use Mathlib's complex
Gaussian integral and improper integration by parts, with no conjectural inputs.

## API and use

- `integrable_moment z n`: absolute integrability for every natural-order moment.
- `gaussian_deriv z x`: derivative in the real variable.
- `moment_recurrence z n`: recurrence valid also at `n = 0`.
- `moment_three_plus_quarter z`: explicit cubic Gaussian/Fourier-transform formula.

The complex parameter `z` is unrestricted. The recurrence supplies higher moments
without differentiating under the integral sign. See the
[module](../../lean/GoldbachCircleToolkit/GaussianCubicMomentsKit.lean) and
[worked examples](../../lean/Examples/GaussianCubicMomentsKitDemo.lean).

## Model and review

- Generating model: `gpt-6.1-sol`.
- Harness: `codex 0.174.0-alpha.17`.
- Human review: publication authorized; no human line-by-line proof review claimed.
- Validation: locked Lean 4.36.0 and Mathlib; per-declaration axiom audit is recorded
  in the PR. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
