# Blaschke envelope certificates

ZanyDReam, Apache-2.0. Prepared with OpenAI Codex (GPT-6 family) assistance.
Automated checks and model review only. No claim of independent human review
or priority for the underlying mathematics.

Blaschke factors, Cauchy estimates, tangent bounds for concave functions
and positive transfer operators are standard. This contribution combines
them to track the constant Fourier mode, Fourier absolute sum and bandwidth
of one majorant. The arithmetic checker reuses the author's logarithm
enclosures and the positive Fourier witness method from
[the cosine transfer submission](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/832).
It implements the single-cosine coefficients directly by binomial expansion
and checks supplied witnesses without a search step.

The [proof and replay guide](../../research_handoff/reports/blaschke_envelope.md)
separates the asymptotic paper argument from the rational inequalities
verified by the [program](../../research_handoff/tools/blaschke_envelope.py).
This is a research handoff outside the certified Lean core.

[BlaschkeEnvelopeKit](BlaschkeEnvelopeKit.md) supplies a separate Lean proof of the construction and the example. The research program is not used to justify any Lean declaration.
