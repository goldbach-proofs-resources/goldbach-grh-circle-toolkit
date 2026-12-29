# PoissonExcessEnvelopeKit

Original pure-Mathlib formalization contributed by `Quimos-M` under Apache-2.0.
Initial formalization assisted by OpenAI Codex (GPT); audited, consolidated into a standalone kit, cleaned for static guards, and verified with Antigravity (Gemini).

This module provides problem-independent tools for bounding excess counts over a threshold of `4` and paired monotone gate paths:

- Exact telescoping identity (`pivot_row`) decomposing `max (∑ x_i - 4, 0)` into an independent inhomogeneous Bernoulli reference `refVal` plus four monotone-gate centered terms (`slope_gates`, `gateWeight_nonneg`).
- Convex Poisson excess upper envelope (`envelope`, `envelope_step`, `ref_envelope`) with explicit numerical caps (`ref_cap`, `ref_cap_wide`) and a chord-through-the-origin bound (`ref_chord`).
- Eight-weight Abel summation inequality for differences of slopes evaluated along two monotone integer paths (`gate_path_eight`, `gate_path`).
- Grid-sampled L2 initial-segment supremum bounds under two-sided (`prefix_cost`) or one-sided lower bounds (`lower_prefix`).

All declarations depend solely on standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` or external hypotheses.
See the worked examples in [PoissonExcessEnvelopeKitDemo.lean](../../lean/Examples/PoissonExcessEnvelopeKitDemo.lean).
