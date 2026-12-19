# Two-sided bounds for cosine transfer operators

ZanyDReam, Apache-2.0. Independent Python standard-library implementation and derivation prepared with OpenAI Codex (GPT-6 family) assistance.

The positivity comparison, Fourier decimation and Taylor estimates are standard. The contribution is a reusable rational witness checker for arbitrary integer expansion bases, including signed multi-harmonic weights, both growth bounds and explicit finite-length prefactors. The program keeps proposal rounding out of the proof and checks the full residual spectrum. No claim of priority or independent human review is made.

See the [derivation and replay example](../../research_handoff/reports/cosine_transfer_bounds.md). This is a computational certificate with a written argument. It has no Lean dependency and is outside the certified core.

[CosineTransferKit](CosineTransferKit.md) formalizes the analytic argument and the two mixed-sign certificates separately. The Lean code does not call the Python verifier.
